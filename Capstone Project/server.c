/*
 * Disaster Response Web App  -  single-file C backend
 * Modules: Admin Dashboard | Disaster Map | SOS + Priority Triage |
 *          Smart Rescue Dispatch + Shelter Allocation
 *
 * Build (Linux/macOS):  gcc server.c -o server -lm
 * Build (Windows MinGW): gcc server.c -o server.exe -lm -lws2_32
 * Run, then open http://localhost:8080
 *
 * Data is kept in memory (resets when the server restarts).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <math.h>
#include <time.h>
#include <ctype.h>

#ifdef _WIN32
  #include <winsock2.h>
  #include <ws2tcpip.h>
  typedef SOCKET sock_t;
  #define CLOSESOCK closesocket
#else
  #include <sys/socket.h>
  #include <netinet/in.h>
  #include <unistd.h>
  typedef int sock_t;
  #define CLOSESOCK close
  #define INVALID_SOCKET (-1)
#endif

#define PORT        8080
#define MAX_INC     500
#define MAX_TEAM    32
#define MAX_SHELTER 32
#define MAXREQ      16384

/* ---------------------------------------------------------------- data */
typedef struct {
    int id;
    char name[64];
    char type[16];          /* medical fire flood trapped food other */
    double lat, lng;
    int people, injured, vulnerable;
    char desc[200];
    char status[12];        /* PENDING DISPATCHED RESOLVED */
    time_t created;
    int team;               /* team id, 0 = none */
    int shelter;            /* shelter id, 0 = none */
    int sheltered;          /* how many people placed in shelter */
    double eta;             /* minutes */
} Incident;

typedef struct {
    int id;
    char name[32];
    char type[16];          /* Medical Fire Boat Rescue */
    double lat, lng;
    int available;
    int assigned;           /* incident id */
} Team;

typedef struct {
    int id;
    char name[48];
    double lat, lng;
    int capacity, occupied, medical;
} Shelter;

static Incident inc[MAX_INC];     static int ninc = 0;
static Team     teams[MAX_TEAM];  static int nteams = 0;
static Shelter  shel[MAX_SHELTER];static int nshel = 0;

/* ------------------------------------------------------------- helpers */
static double hav(double la1, double lo1, double la2, double lo2) {
    double R = 6371.0, p = M_PI / 180.0;
    double dla = (la2 - la1) * p, dlo = (lo2 - lo1) * p;
    double a = sin(dla/2)*sin(dla/2) + cos(la1*p)*cos(la2*p)*sin(dlo/2)*sin(dlo/2);
    return 2 * R * asin(sqrt(a));
}

/* growable string buffer */
typedef struct { char *d; size_t n, cap; } Buf;
static void binit(Buf *b) { b->cap = 4096; b->n = 0; b->d = malloc(b->cap); b->d[0] = 0; }
static void bgrow(Buf *b, size_t need) {
    if (b->n + need + 1 > b->cap) {
        while (b->n + need + 1 > b->cap) b->cap *= 2;
        b->d = realloc(b->d, b->cap);
    }
}
static void bputs(Buf *b, const char *s) {
    size_t l = strlen(s); bgrow(b, l); memcpy(b->d + b->n, s, l + 1); b->n += l;
}
static void bprintf(Buf *b, const char *fmt, ...) {
    char tmp[1024];
    va_list ap; va_start(ap, fmt); vsnprintf(tmp, sizeof tmp, fmt, ap); va_end(ap);
    bputs(b, tmp);
}
static void bjson(Buf *b, const char *s) {           /* JSON-escaped string */
    bputs(b, "\"");
    for (; *s; s++) {
        unsigned char c = (unsigned char)*s;
        char t[3] = {0, 0, 0};
        if (c == '"' || c == '\\') { t[0] = '\\'; t[1] = c; bputs(b, t); }
        else if (c < 32) bputs(b, " ");
        else { t[0] = c; bputs(b, t); }
    }
    bputs(b, "\"");
}

static void urldecode(char *dst, const char *src, size_t n) {
    size_t j = 0;
    for (size_t i = 0; src[i] && j + 1 < n; i++) {
        if (src[i] == '+') dst[j++] = ' ';
        else if (src[i] == '%' && isxdigit((unsigned char)src[i+1]) && isxdigit((unsigned char)src[i+2])) {
            char h[3] = { src[i+1], src[i+2], 0 };
            dst[j++] = (char)strtol(h, NULL, 16); i += 2;
        } else dst[j++] = src[i];
    }
    dst[j] = 0;
}
static int get_param(const char *s, const char *key, char *out, size_t n) {
    out[0] = 0;
    size_t kl = strlen(key);
    const char *p = s;
    while (p && *p) {
        if (strncmp(p, key, kl) == 0 && p[kl] == '=') {
            const char *v = p + kl + 1;
            size_t len = strcspn(v, "&");
            char tmp[512];
            if (len >= sizeof tmp) len = sizeof tmp - 1;
            memcpy(tmp, v, len); tmp[len] = 0;
            urldecode(out, tmp, n);
            return 1;
        }
        p = strchr(p, '&'); if (p) p++;
    }
    return 0;
}

/* ------------------------------------------------------------- triage */
static int priority(const Incident *in) {
    int base = 15;
    if (!strcmp(in->type, "trapped")) base = 45;
    else if (!strcmp(in->type, "medical")) base = 40;
    else if (!strcmp(in->type, "fire")) base = 40;
    else if (!strcmp(in->type, "flood")) base = 30;
    int s = base;
    if (in->injured) s += 25;
    int pp = in->people * 2; if (pp > 20) pp = 20;
    s += pp;
    if (in->vulnerable) s += 15;
    if (!strcmp(in->status, "PENDING")) {            /* waiting-time bonus */
        int mins = (int)(difftime(time(NULL), in->created) / 60.0);
        int bonus = mins / 2; if (bonus > 15) bonus = 15;
        s += bonus;
    }
    return s > 100 ? 100 : s;
}
static const char *level(int p) {
    return p >= 80 ? "CRITICAL" : p >= 55 ? "HIGH" : p >= 30 ? "MEDIUM" : "LOW";
}

/* ------------------------------------------------------------ dispatch */
static const char *pref_type(const char *t) {
    if (!strcmp(t, "medical")) return "Medical";
    if (!strcmp(t, "fire"))    return "Fire";
    if (!strcmp(t, "flood"))   return "Boat";
    return "Rescue";
}

static int do_dispatch(Incident *in) {
    if (strcmp(in->status, "PENDING")) return 0;
    const char *pref = pref_type(in->type);

    /* nearest available team, with a 25 km penalty for the wrong specialty */
    int bt = -1; double bs = 1e18, bd = 0;
    for (int i = 0; i < nteams; i++) {
        if (!teams[i].available) continue;
        double d = hav(teams[i].lat, teams[i].lng, in->lat, in->lng);
        double s = d + (strcmp(teams[i].type, pref) ? 25.0 : 0.0);
        if (s < bs) { bs = s; bt = i; bd = d; }
    }
    if (bt < 0) return 0;

    /* shelter allocation */
    int bsh = -1; double bss = 1e18;
    if (in->people > 0) {
        for (int i = 0; i < nshel; i++) {            /* pass 1: fits everyone */
            int fr = shel[i].capacity - shel[i].occupied;
            if (fr < in->people) continue;
            double s = hav(shel[i].lat, shel[i].lng, in->lat, in->lng);
            if (in->injured && !shel[i].medical) s += 8.0;   /* prefer medical shelter */
            if (s < bss) { bss = s; bsh = i; }
        }
        if (bsh < 0) {                               /* pass 2: most free space */
            int best = 0;
            for (int i = 0; i < nshel; i++) {
                int fr = shel[i].capacity - shel[i].occupied;
                if (fr > best) { best = fr; bsh = i; }
            }
        }
    }
    if (bsh >= 0) {
        int fr = shel[bsh].capacity - shel[bsh].occupied;
        in->sheltered = in->people < fr ? in->people : fr;
        shel[bsh].occupied += in->sheltered;
        in->shelter = shel[bsh].id;
    }

    teams[bt].available = 0;
    teams[bt].assigned = in->id;
    in->team = teams[bt].id;
    in->eta = bd / 40.0 * 60.0 + 2.0;                /* 40 km/h + 2 min prep */
    strcpy(in->status, "DISPATCHED");
    return 1;
}

static int do_resolve(Incident *in) {
    if (strcmp(in->status, "DISPATCHED")) return 0;
    for (int i = 0; i < nteams; i++)
        if (teams[i].id == in->team) { teams[i].available = 1; teams[i].assigned = 0; }
    strcpy(in->status, "RESOLVED");
    return 1;
}

static int cmp_idx(const void *a, const void *b) {
    int pa = priority(&inc[*(const int *)a]), pb = priority(&inc[*(const int *)b]);
    return pb - pa;
}
static int dispatch_all(void) {
    int idx[MAX_INC], n = 0, done = 0;
    for (int i = 0; i < ninc; i++) if (!strcmp(inc[i].status, "PENDING")) idx[n++] = i;
    qsort(idx, n, sizeof(int), cmp_idx);             /* highest priority first */
    for (int i = 0; i < n; i++) done += do_dispatch(&inc[idx[i]]);
    return done;
}

/* ---------------------------------------------------------------- data */
static int add_incident(const char *name, const char *type, double lat, double lng,
                        int people, int injured, int vulnerable, const char *desc) {
    if (ninc >= MAX_INC) return 0;
    Incident *in = &inc[ninc];
    memset(in, 0, sizeof *in);
    in->id = ninc + 1;
    snprintf(in->name, sizeof in->name, "%s", name[0] ? name : "Anonymous");
    snprintf(in->type, sizeof in->type, "%s", type);
    in->lat = lat; in->lng = lng;
    in->people = people; in->injured = injured; in->vulnerable = vulnerable;
    snprintf(in->desc, sizeof in->desc, "%s", desc);
    strcpy(in->status, "PENDING");
    in->created = time(NULL);
    ninc++;
    return in->id;
}
static void add_team(const char *n, const char *t, double la, double lo) {
    Team *x = &teams[nteams]; x->id = nteams + 1;
    snprintf(x->name, sizeof x->name, "%s", n); snprintf(x->type, sizeof x->type, "%s", t);
    x->lat = la; x->lng = lo; x->available = 1; x->assigned = 0; nteams++;
}
static void add_shelter(const char *n, double la, double lo, int cap, int med) {
    Shelter *x = &shel[nshel]; x->id = nshel + 1;
    snprintf(x->name, sizeof x->name, "%s", n);
    x->lat = la; x->lng = lo; x->capacity = cap; x->occupied = 0; x->medical = med; nshel++;
}
static void seed(void) {
    ninc = nteams = nshel = 0;
    add_team("Alpha Medical",  "Medical", 13.0827, 80.2707);
    add_team("Bravo Fire",     "Fire",    13.1143, 80.1098);
    add_team("Charlie Boat",   "Boat",    13.0067, 80.2570);
    add_team("Delta Rescue",   "Rescue",  13.0850, 80.2101);
    add_team("Echo Medical",   "Medical", 13.2167, 80.3200);
    add_team("Foxtrot Rescue", "Rescue",  12.9249, 80.1000);
    add_shelter("Avadi Community Hall",   13.1147, 80.1018, 150, 0);
    add_shelter("Anna Nagar Govt School", 13.0850, 80.2101, 200, 0);
    add_shelter("Tambaram Relief Camp",   12.9249, 80.1275, 120, 0);
    add_shelter("Nehru Stadium Hub",      13.0836, 80.2753, 300, 1);
    add_incident("Ravi",   "flood",   13.0500, 80.2200, 6, 0, 1, "Water entering ground floor, elderly parents inside");
    add_incident("Meena",  "medical", 13.1100, 80.1500, 2, 1, 0, "Injured leg after wall collapse");
    add_incident("Suresh", "trapped", 12.9600, 80.1400, 4, 1, 1, "Trapped on first floor, stairs washed out");
}

/* ------------------------------------------------------------ JSON api */
static void state_json(Buf *b) {
    bprintf(b, "{\"now\":%ld,\"incidents\":[", (long)time(NULL));
    for (int i = 0; i < ninc; i++) {
        Incident *x = &inc[i]; int p = priority(x);
        if (i) bputs(b, ",");
        bprintf(b, "{\"id\":%d,\"name\":", x->id); bjson(b, x->name);
        bputs(b, ",\"type\":"); bjson(b, x->type);
        bprintf(b, ",\"lat\":%.5f,\"lng\":%.5f,\"people\":%d,\"injured\":%d,\"vulnerable\":%d,\"desc\":",
                x->lat, x->lng, x->people, x->injured, x->vulnerable);
        bjson(b, x->desc);
        bputs(b, ",\"status\":"); bjson(b, x->status);
        bprintf(b, ",\"priority\":%d,\"level\":\"%s\",\"team\":%d,\"shelter\":%d,\"sheltered\":%d,"
                   "\"eta\":%.0f,\"ageMin\":%d}",
                p, level(p), x->team, x->shelter, x->sheltered, x->eta,
                (int)(difftime(time(NULL), x->created) / 60.0));
    }
    bputs(b, "],\"teams\":[");
    for (int i = 0; i < nteams; i++) {
        Team *t = &teams[i]; if (i) bputs(b, ",");
        bprintf(b, "{\"id\":%d,\"name\":", t->id); bjson(b, t->name);
        bputs(b, ",\"type\":"); bjson(b, t->type);
        bprintf(b, ",\"lat\":%.5f,\"lng\":%.5f,\"available\":%d,\"assigned\":%d}",
                t->lat, t->lng, t->available, t->assigned);
    }
    bputs(b, "],\"shelters\":[");
    for (int i = 0; i < nshel; i++) {
        Shelter *s = &shel[i]; if (i) bputs(b, ",");
        bprintf(b, "{\"id\":%d,\"name\":", s->id); bjson(b, s->name);
        bprintf(b, ",\"lat\":%.5f,\"lng\":%.5f,\"capacity\":%d,\"occupied\":%d,\"medical\":%d}",
                s->lat, s->lng, s->capacity, s->occupied, s->medical);
    }
    bputs(b, "]}");
}

/* ---------------------------------------------------------------- http */
static void send_all(sock_t c, const char *d, size_t n) {
    while (n > 0) {
        int r = send(c, d, (int)n, 0);
        if (r <= 0) return;
        d += r; n -= r;
    }
}
static void respond(sock_t c, int code, const char *ctype, const char *body, size_t blen) {
    char h[256];
    const char *msg = code == 200 ? "OK" : code == 400 ? "Bad Request" : code == 404 ? "Not Found" : "Error";
    int hl = snprintf(h, sizeof h,
        "HTTP/1.1 %d %s\r\nContent-Type: %s\r\nContent-Length: %zu\r\n"
        "Cache-Control: no-store\r\nConnection: close\r\n\r\n", code, msg, ctype, blen);
    send_all(c, h, hl);
    send_all(c, body, blen);
}
static void respond_json(sock_t c, int code, const char *s) {
    respond(c, code, "application/json", s, strlen(s));
}

static const char *ci_find(const char *h, const char *needle) {
    size_t nl = strlen(needle);
    for (; *h; h++) {
        size_t i = 0;
        while (i < nl && h[i] && tolower((unsigned char)h[i]) == tolower((unsigned char)needle[i])) i++;
        if (i == nl) return h;
    }
    return NULL;
}

static void serve_index(sock_t c) {
    const char *paths[] = { "public/index.html", "../public/index.html", "index.html" };
    for (int i = 0; i < 3; i++) {
        FILE *f = fopen(paths[i], "rb");
        if (!f) continue;
        fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
        char *buf = malloc(n + 1);
        size_t rd = fread(buf, 1, n, f); fclose(f);
        respond(c, 200, "text/html; charset=utf-8", buf, rd);
        free(buf);
        return;
    }
    const char *m = "public/index.html not found. Run the server from the project folder.";
    respond(c, 404, "text/plain", m, strlen(m));
}

static void handle(sock_t c) {
    static char req[MAXREQ + 1];
    int len = 0, hdr_end = -1, clen = 0;
    while (len < MAXREQ) {
        int r = recv(c, req + len, MAXREQ - len, 0);
        if (r <= 0) break;
        len += r; req[len] = 0;
        char *he = strstr(req, "\r\n\r\n");
        if (he) {
            hdr_end = (int)(he - req) + 4;
            const char *cl = ci_find(req, "content-length:");
            if (cl) clen = atoi(cl + 15);
            if (len >= hdr_end + clen) break;
        }
    }
    if (hdr_end < 0) return;

    char method[8] = {0}, path[256] = {0};
    sscanf(req, "%7s %255s", method, path);
    char *query = strchr(path, '?');
    if (query) { *query = 0; query++; } else query = "";
    const char *body = req + hdr_end;
    char val[300];

    if (!strcmp(method, "GET") && (!strcmp(path, "/") || !strcmp(path, "/index.html"))) {
        serve_index(c);
    }
    else if (!strcmp(method, "GET") && !strcmp(path, "/api/state")) {
        Buf b; binit(&b); state_json(&b);
        respond(c, 200, "application/json", b.d, b.n); free(b.d);
    }
    else if (!strcmp(method, "POST") && !strcmp(path, "/api/sos")) {
        char name[64], type[16], desc[200];
        get_param(body, "name", name, sizeof name);
        get_param(body, "type", type, sizeof type);
        get_param(body, "desc", desc, sizeof desc);
        get_param(body, "lat", val, sizeof val); double lat = atof(val);
        get_param(body, "lng", val, sizeof val); double lng = atof(val);
        get_param(body, "people", val, sizeof val); int people = atoi(val);
        get_param(body, "injured", val, sizeof val); int injured = atoi(val) ? 1 : 0;
        get_param(body, "vulnerable", val, sizeof val); int vul = atoi(val) ? 1 : 0;
        const char *ok[] = { "medical", "fire", "flood", "trapped", "food", "other" };
        int valid = 0;
        for (int i = 0; i < 6; i++) if (!strcmp(type, ok[i])) valid = 1;
        if (!valid) strcpy(type, "other");
        if (people < 1) people = 1;
        if (people > 500) people = 500;
        if (lat < -90 || lat > 90 || lng < -180 || lng > 180 || (lat == 0 && lng == 0)) {
            respond_json(c, 400, "{\"ok\":false,\"error\":\"Invalid location\"}");
        } else {
            int id = add_incident(name, type, lat, lng, people, injured, vul, desc);
            if (!id) respond_json(c, 400, "{\"ok\":false,\"error\":\"Incident store full\"}");
            else {
                int p = priority(&inc[id - 1]);
                char out[160];
                snprintf(out, sizeof out, "{\"ok\":true,\"id\":%d,\"priority\":%d,\"level\":\"%s\"}", id, p, level(p));
                respond_json(c, 200, out);
            }
        }
    }
    else if (!strcmp(method, "POST") && !strcmp(path, "/api/dispatch")) {
        if (!get_param(body, "id", val, sizeof val)) get_param(query, "id", val, sizeof val);
        int id = atoi(val);
        if (id < 1 || id > ninc) respond_json(c, 400, "{\"ok\":false,\"error\":\"Unknown incident\"}");
        else if (do_dispatch(&inc[id - 1])) respond_json(c, 200, "{\"ok\":true}");
        else respond_json(c, 200, "{\"ok\":false,\"error\":\"No free team or already dispatched\"}");
    }
    else if (!strcmp(method, "POST") && !strcmp(path, "/api/dispatch_all")) {
        char out[64]; snprintf(out, sizeof out, "{\"ok\":true,\"dispatched\":%d}", dispatch_all());
        respond_json(c, 200, out);
    }
    else if (!strcmp(method, "POST") && !strcmp(path, "/api/resolve")) {
        if (!get_param(body, "id", val, sizeof val)) get_param(query, "id", val, sizeof val);
        int id = atoi(val);
        if (id < 1 || id > ninc) respond_json(c, 400, "{\"ok\":false,\"error\":\"Unknown incident\"}");
        else if (do_resolve(&inc[id - 1])) respond_json(c, 200, "{\"ok\":true}");
        else respond_json(c, 200, "{\"ok\":false,\"error\":\"Incident is not dispatched\"}");
    }
    else if (!strcmp(method, "POST") && !strcmp(path, "/api/reset")) {
        seed(); respond_json(c, 200, "{\"ok\":true}");
    }
    else {
        const char *m = "Not found";
        respond(c, 404, "text/plain", m, strlen(m));
    }
}

int main(void) {
#ifdef _WIN32
    WSADATA w;
    if (WSAStartup(MAKEWORD(2, 2), &w)) { fprintf(stderr, "WSAStartup failed\n"); return 1; }
#endif
    seed();
    sock_t s = socket(AF_INET, SOCK_STREAM, 0);
    if (s == INVALID_SOCKET) { perror("socket"); return 1; }
    int yes = 1;
    setsockopt(s, SOL_SOCKET, SO_REUSEADDR, (const char *)&yes, sizeof yes);
    struct sockaddr_in a;
    memset(&a, 0, sizeof a);
    a.sin_family = AF_INET;
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);      /* local machine only */
    a.sin_port = htons(PORT);
    if (bind(s, (struct sockaddr *)&a, sizeof a) < 0) { perror("bind (port in use?)"); return 1; }
    listen(s, 16);
    printf("Disaster Response app running at http://localhost:%d  (Ctrl+C to stop)\n", PORT);
    fflush(stdout);
    for (;;) {
        sock_t c = accept(s, NULL, NULL);
        if (c == INVALID_SOCKET) continue;
        handle(c);
        CLOSESOCK(c);
    }
}
