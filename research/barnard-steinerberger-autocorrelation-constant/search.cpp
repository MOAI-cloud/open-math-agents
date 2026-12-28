// Floating point search only. Never use its exit code as a proof.
// The B/W/A/S/L/E stream on stdout has to pass check.py.
// Build with -std=c++20 -DDEG=... -DGRID=... (or use run.py).
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <memory>
#include <numbers>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
constexpr double pi = numbers::pi;
double sq(double x) { return x * x; }

constexpr int N = DEG, M = GRID;
// For the larger subproblems use (5), which has two extra constraints.
constexpr bool hull = (N >= 80);
constexpr int D = 3 * N + 4 + 2 * hull;
static_assert(N >= 24 && M > 2 * N && M % 2 == 0);

template <int n> struct alignas(64) Vec {
    double d[n]{};
    double &operator[](int i) { return d[i]; }
    double operator[](int i) const { return d[i]; }
    void clear() { memset(d, 0, sizeof d); }
    double dot(const Vec &x) const {
        double u = 0;
        for (int i = 0; i < n; ++i)
            u += d[i] * x[i];
        return u;
    }
    void axpy(double a, const Vec &x) {
        for (int i = 0; i < n; ++i)
            d[i] += a * x[i];
    }
    double high() const {
        double u = -1e30;
        for (int i = 0; i < n; ++i)
            u = max(u, d[i]);
        return u;
    }
};
using V = Vec<D>;
using G = Vec<M>;
struct Arc {
    double a = 0, d = pi, r = 0, R = 1;
    double ca, sa, cd, sd;
    void set(double a0, double d0) {
        a = remainder(a0, 2 * pi);
        d = d0;
        ca = cos(a);
        sa = sin(a);
        cd = cos(d);
        sd = sin(d);
    }
};

struct Active;
struct State {
    V z;
    shared_ptr<Active> active;
};
struct Result {
    V z, dual, mag;
    double margin, err;
};
// Revised primal simplex, phase I. An old angular column which has gone
// out of range after a split gets cost one. This keeps the initial basis
// feasible in the child. New columns are priced by the oracles below.
// Coordinates 1..N and N+1..2N carry the two components of the moments,
// 2N+1..3N carry their lengths. P and R enforce the two normalizations,
// W selects the power strip. In (5), Z and Y constrain the second
// and first magnitudes. Coordinate 0 is unused.
struct Active {
    static constexpr int P = 3 * N + 1, R = 3 * N + 2, W = 3 * N + 3, Z = 3 * N + 4, Y = 3 * N + 5;
    V Q[D], A[D]; // inverse rows, basis columns
    int j[D]{};   // angular index, 0 (grid), -1 (radial), -2 (artificial)
    double X[D]{}, w[D]{}, cost[D]{};
    bool valid = false;
    int updates = 0;
    void setup(double *rad) {
        if constexpr (hull) {
            for (int k : {Z, Y}) {
                A[k][k] = Q[k][k] = 1;
                cost[k] = 1;
                j[k] = -2;
            }
        }
        A[W][W] = Q[W][W] = 1;
        cost[W] = 1;
        j[W] = -2;
        A[P][P] = A[R][R] = 1;
        j[P] = 0;
        j[R] = -1;
        Q[P][P] = Q[R][R] = 1;
        X[P] = X[R] = 1;
        for (int k = 1; k <= N; k++) {
            auto t = rad[k];
            A[R][2 * N + k] = -t;
            for (int l = 0; l < 3; l++) {
                int i = k + l * N;
                double a = (2 * pi / 3) * l + 0.125 * k;
                j[i] = k;
                A[i][k] = cos(a);
                A[i][k + N] = sin(a);
                A[i][2 * N + k] = 1;
                Q[i][k] = 2 * cos(a) / 3;
                Q[i][k + N] = 2 * sin(a) / 3;
                Q[i][2 * N + k] = 1. / 3;
                Q[i][R] = X[i] = t / 3;
            }
        }
        valid = true;
    }
    // Occasionally rebuild the inverse to control roundoff.
    bool invert() {
        alignas(64) V T[D];
        for (int i = 1; i < D; i++) {
            for (int l = 1; l < D; l++)
                T[i][l] = A[l][i];
            Q[i].clear();
            Q[i][i] = 1;
        }
        for (int i = 1; i < D; i++) {
            int k = i;
            for (int l = i + 1; l < D; l++)
                if (abs(T[l][i]) > abs(T[k][i]))
                    k = l;
            if (abs(T[k][i]) < 1.e-14) {
                valid = false;
                return false;
            }
            if (k != i) {
                swap(T[k], T[i]);
                swap(Q[k], Q[i]);
            }
            double sc = 1. / T[i][i];
            for (int l = 1; l < D; l++)
                T[i][l] *= sc, Q[i][l] *= sc;
            for (int l = 1; l < D; l++) {
                if (l == i || T[l][i] == 0.)
                    continue;
                double u = -T[l][i];
                T[l].axpy(u, T[i]);
                Q[l].axpy(u, Q[i]);
            }
        }
        for (int i = 1; i < D; i++)
            X[i] = Q[i][P] + Q[i][R];
        updates = 0;
        return true;
    }
    // Negative simplex multipliers and current artificial mass.
    V dir(double &gap) {
        V d;
        gap = 0;
        for (int i = 1; i < D; i++) {
            if (cost[i] == 0.)
                continue;
            d.axpy(-cost[i], Q[i]);
            gap += cost[i] * X[i];
        }
        return d;
    }
    bool pivot(const V &b, int k) {
        double z = 1e40;
        for (int i = 1; i < D; i++) {
            double x;
            if (k > 0)
                x = Q[i][k] * b[k] + Q[i][k + N] * b[k + N] + Q[i][k + 2 * N];
            else if (k < 0) {
                x = Q[i][R] + Q[i][W] * b[W];
                if constexpr (hull)
                    x += Q[i][Z] * b[Z] + Q[i][Y] * b[Y];
                for (int l = 2 * N + 1; l <= 3 * N; l++)
                    x += Q[i][l] * b[l];
            } else {
                x = Q[i][P];
                for (int l = 1; l <= 2 * N; l++)
                    x += Q[i][l] * b[l];
            }
            w[i] = x;
            if (x > 1e-10)
                z = min(z, (max(0., X[i]) + 3e-12) / x);
        }
        int out = 0;
        for (int i = 1; i < D; i++)
            if (w[i] > w[out] + 1e-10 && X[i] <= w[i] * z)
                out = i;
        if (out == 0)
            return false;
        double a = 1. / w[out];
        for (int i = 0; i < D; i++)
            Q[out][i] *= a;
        X[out] *= a;
        for (int i = 1; i < D; i++) {
            if (i == out || w[i] == 0.)
                continue;
            Q[i].axpy(-w[i], Q[out]);
            X[i] -= w[i] * X[out];
        }
        cost[out] = 0;
        A[out] = b;
        j[out] = k;
        ++updates;
        return true;
    }
};
struct Solver {
    // Midpoint integration of the lower example. These phases merely
    // choose where to subdivide. Every complementary arc is checked too.
    double hint(int j) const {
        constexpr double a[8] = {0,          .36264067,  .78039236,  1.21610529,
                                 1.62450409, 1.96399363, 2.21512672, 2.37605775};
        constexpr double b[8] = {2.37605775, 2.42557728, 2.46656174, 2.49896425,
                                 2.52285637, 2.53843282, 2.54600850, 2.54600850};
        constexpr int count = 8192;
        double x = 1, y = 0;
        for (int i = 0; i < count; i++) {
            double u = (i + .5) / count;
            if (u < .16)
                continue;
            double t = u < .68 ? (u - .16) / .52 : min(1., (u - .68) / .16);
            double c[8];
            copy_n(u < .68 ? a : b, 8, c);
            for (int k = 7; k > 0; k--)
                for (int r = 0; r < k; r++)
                    c[r] += (c[r + 1] - c[r]) * t;
            double theta = 2 * pi * j * u / L;
            x += cos(theta) * c[0] / count;
            y += sin(theta) * c[0] / count;
        }
        return atan2(y, x);
    }
    double wref = .014, wobble = .45, pc[N + 1];
    using LL = long long;
    struct Sector {
        LL l, h;
    };
    Sector sector[N + 1];
    LL turn;
    void leaf(const Result &r) {
        cout << "L " << llround(lastlambda * (1LL << (hull ? 58 : 48)));
        if constexpr (hull)
            cout << " " << llround(lastzeta * (1LL << 50)) << " " << llround(lastnu * (1LL << 46));
        for (int i = 1; i <= 2 * N; i++)
            cout << " " << llround(r.dual[i] * (1LL << (hull ? 42 : 32)));
        cout << "\n";
        leaves++;
    }
    G F[2 * N + 1];
    double tap[N + 1], b[N + 1], R, H;
    Arc A[N + 1];
    static constexpr double L = 2.79631;
    double c, t0, t1, relax = .70, penal = .2, expw = 2.4;
    int iterations = hull ? 1300 : 1100, limit = 130000;
    long long nodes = 0, leaves = 0, steps = 0, maxd = 0;

    static constexpr int anchor = 8;
    static constexpr double margin_tol = hull ? 4e-9 : 2e-8;
    void init() {
        R = 1 - 2 * c;
        for (int j = 0; j <= N; j++) {
            double f = 2 * pi * j / L;
            b[j] = j == 0 ? 2 * c : 2 * c * sin(f) / f;
            int l = M - N - 1;
            double a = pi / (l + 2);
            tap[j] = ((1. - (j + 1.) / (l + 2)) * cos(j * a) + sin((j + 1) * a) / sin(a) / (l + 2));
            for (int k = 0; k < M; k++) {
                if (j > 0) {
                    F[j][k] = cos(2 * pi * j * k / M);
                    F[j + N][k] = sin(2 * pi * j * k / M);
                }
            }
        }
        H = R + b[2];
        t1 = min(t1, sqrt(b[1] + R));
        for (int j = 3; j <= N; j += 2)
            t0 = max(t0, sqrt(max(0., b[1] - b[j] - (j * j - 1) * .25 * H)));
        if (t0 > t1 + 1e-13)
            throw runtime_error("invalid t");
        for (int j = 1; j <= N; j++) {
            double lo, hi;
            if (j % 2) {
                lo = b[j] + sq(t0) - b[1] - (j * j - 1) * .25 * H;
                hi = min(b[j] + R, b[j] + sq(t1) - b[1] + (j * j - 1) * .25 * H);
            } else {
                lo = b[j] + R - j * j * .25 * H;
                hi = b[j] + R;
            }
            A[j].r = sqrt(max(0., lo)) * tap[j];
            A[j].R = sqrt(max(0., hi)) * tap[j];
            A[j].set(0, pi);
        }
        A[1].set(pi / (2 * anchor), pi / (2 * anchor));
        A[anchor].set(0, 0);
        setup();
        if constexpr (hull)
            readMesh();
        else
            restrictW();
        turn = (1LL << 36) * anchor;
        double phase[N + 1];
        for (int j = 1; j <= N; j++)
            phase[j] = hint(j);
        double dif = remainder(phase[1] * anchor - phase[anchor], 2 * pi) / anchor;
        double ss = dif > 0 ? 1. : -1.;
        for (int j = 1; j <= N; j++)
            pc[j] = remainder(ss * (phase[j] - j * (phase[1] - dif)), 2 * pi);
        for (int j = 1; j <= N; j++)
            sector[j] = {0, turn};
        sector[1] = {0, turn / (2 * anchor)};
        sector[anchor] = {0, 0};
    }
    G dual(const V &d) const {
        G u;
        for (int i = 1; i <= 2 * N; i++)
            u.axpy(d[i], F[i]);
        return u;
    }
    static constexpr int K = M / 2 + 1;
    Vec<K> g[N + 1], powerRow;
    void setup() {
        for (int k = 0; k < K; k++) {
            if constexpr (hull) {
                g[1][k] = 1;
                for (int j = 2; j <= N; j++)
                    g[j][k] = 2 * g[j - 1][k] - g[j - 2][k] + 2 * F[j - 1][k] / tap[j - 1];
            } else {
                g[2][k] = 1;
                g[3][k] = 2 * F[1][k] / tap[1];
                for (int j = 4; j <= N; j++)
                    g[j][k] = 2 * g[j - 2][k] - g[j - 4][k] + 2 * F[j - 2][k] / tap[j - 2];
            }
            if (indexW > 0)
                powerRow[k] = g[indexW][k];
            else {
                for (int j = 10; j <= -indexW; j += 2)
                    powerRow[k] += g[j][k];
                powerRow[k] /= (-indexW - 8) / 2;
            }
        }
    }
    template <int n> static int maxi(const Vec<n> &x) {
        double maxv = x.high();
        for (int k = 0; k < n; k++)
            if (x[k] == maxv)
                return k;
        throw runtime_error("invalid basis");
    }
    // Support function of the probability simplex on the grid.
    V pmax(const V &d) const {
        auto xx = dual(d);
        int k = maxi(xx);
        V p;
        for (int j = 1; j <= 2 * N; j++)
            p[j] = F[j][k];
        return p;
    }
    static double minimizer(double a, double b, double l, double h) {
        if (a <= 0)
            return (h + l) * a + b < 0 ? h : l;
        return clamp(-b / (2 * a), l, h);
    }
    int indexW = 24;
    double wmin, wmax;
    mutable double lastlambda = 0;
    double lambdaPlus[N + 1], lambdaMinus[N + 1];
    // Minimize a convex piecewise linear bound for either sign of
    // integral p_j d sigma on the current W strip. Any lambda is sound.
    double amb(const Vec<K> &y, double &lam) const {
        double l = -4096, r = 4096;
        for (int it = 0; it < 56; it++) {
            lam = (l + r) / 2;
            Vec<K> z = y;
            z.axpy(-lam, powerRow);
            int k = maxi(z);
            double derivative = (lam >= 0 ? wmax : wmin) - (z[k] > 0 ? H * powerRow[k] : 0.);
            if (derivative < 0)
                l = lam;
            else
                r = lam;
        }
        Vec<K> z = y;
        z.axpy(-lam, powerRow);
        return max(0., z.high()) * H + lam * (lam >= 0 ? wmax : wmin);
    }
    void restrictW() {
        for (int j = 3; j <= N; j++) {
            double l = sq(A[j].r / tap[j]), h = sq(A[j].R / tap[j]);
            double base = b[j] + (j % 2 ? sq(t0) - b[1] : R);
            double upper = b[j] + (j % 2 ? sq(t1) - b[1] : R);
            Vec<K> a = g[j];
            for (int i = 0; i < K; i++)
                a[i] *= -1;
            l = max(l, base - amb(g[j], lambdaPlus[j]) - 1e-11);
            h = min(h, upper + amb(a, lambdaMinus[j]) + 1e-11);
            if (h < l)
                h = l;
            A[j].r = sqrt(l) * tap[j];
            A[j].R = sqrt(h) * tap[j];
        }
    }

    static constexpr double rowScale = hull ? 4 : 5, rowZ = 64, rowY = 135;
    // In a type A block the Python program supplies the mesh and the
    // affine inequalities used for each square root. They are checked
    // independently. Cache only the extrema needed at a phase leaf.
    string mesh;
    static constexpr int J = K + 1;
    Vec<J> plus[N + 1], minus[N + 1], zz, ww, yy;
    mutable double lastzeta = 0, lastnu = 0;
    void readMesh() {
        istringstream in(mesh);
        string a;
        int idx, mix, marker;
        long long start, stop, be, et;
        in >> a >> idx >> start >> stop >> mix >> be >> et >> marker;
        if (!in || a != "A" || idx != indexW || marker != 0 || start != llround(wmin * 1e9) ||
            stop != llround(wmax * 1e9))
            throw runtime_error("invalid mesh header");
        double beta = be * 1e-6, eta = et * 1e-6;
        double dmax = b[1] + R - sq(t0), dmin = max(0., b[1] + R - sq(t1));
        double radius[N + 1] = {};
        for (int j = 3; j <= N; j++) {
            long long v;
            if (!(in >> v) || v <= 0)
                throw runtime_error("bad tangent");
            radius[j] = v * 1e-9;
        }
        for (int k = 0; k < K; k++) {
            double den = powerRow[k] + beta * g[2][k] + eta;
            if (!(den > 0))
                throw runtime_error("bad denominator");
            yy[k] = (wmax + beta * H + eta * dmax) / den;
            zz[k] = yy[k] * g[2][k];
            ww[k] = yy[k] * powerRow[k];
        }
        for (int j = 3; j <= N; j++) {
            int count;
            if (!(in >> count) || count < 2 || count > 256)
                throw runtime_error("mesh size");
            vector<long long> grid(count), weights(5 * (count - 1));
            for (auto &v : grid)
                in >> v;
            for (auto &v : weights)
                in >> v;
            if (!in)
                throw runtime_error("truncated mesh");
            for (int i = 0; i < J; i++) {
                double x = yy[i], z = zz[i], w = ww[i], r = radius[j];
                double y = b[j] + R - (i == K ? 0. : x * g[j][i]);
                double tangent = (y + r * r) / (2 * r), floor = tangent;
                double f[5] = {1 - w / wmax, (w - wmin) / wmax, 1 - z / H, 1 - x / dmax,
                               (x - dmin) / dmax};
                for (int k = 0; k < count - 1; k++) {
                    double u = grid[k] * 1e-7, v = grid[k + 1] * 1e-7;
                    double value = (y + u * v) / (u + v);
                    for (int l = 0; l < 5; l++)
                        value -= f[l] * weights[5 * k + l] * 1e-10;
                    floor = min(floor, value);
                }
                plus[j][i] = floor * tap[j];
                minus[j][i] = tangent * tap[j];
            }
        }
    }
    double affine(const double *m, double *rad, double lam, double &wcol, double ze, double &zcol,
                  double nu, double &ycol) const {
        Vec<J> v;
        for (int j = 3; j <= N; j++)
            v.axpy(m[j], m[j] < 0 ? minus[j] : plus[j]);
        v.axpy(lam, ww);
        v.axpy(ze, zz);
        v.axpy(nu, yy);
        int i = min_element(v.d, v.d + J) - v.d;
        double h = minimizer(ze, m[2] * tap[2], 0, sqrt(H));
        double t = minimizer(nu, m[1] * tap[1], t0, t1);
        double w = lam >= 0 ? wmax : wmin;
        lastlambda = lam;
        lastzeta = ze;
        lastnu = nu;
        wcol = rowScale * (w - ww[i]);
        zcol = rowZ * (zz[i] + h * h - H);
        ycol = rowY * (yy[i] + t * t - b[1] - R);
        rad[1] = t * tap[1];
        rad[2] = h * tap[2];
        for (int j = 3; j <= N; j++)
            rad[j] = (m[j] < 0 ? minus[j] : plus[j])[i];
        return v[i] + ze * (h * h - H) + m[2] * rad[2] + nu * (t * t - b[1] - R) + m[1] * rad[1] -
               lam * w;
    }

    // Radial support oracle. It returns both the lower bound and a
    // generating column. A chord bounds the square root from below,
    // and a tangent bounds it from above. After combining the moments,
    // two scalar quadratics and a grid maximum remain.
    double power(const double *m, double *rad, double lam, double &wcol) const {
        double lp[N + 1], sl[N + 1], ct[N + 1], at = 0;
        Vec<K> xx;
        for (int j = 1; j <= N; j++) {
            auto &s = A[j];
            lp[j] = m[j] * tap[j];
            if (j <= 2)
                continue;
            double l = s.r / tap[j], u = s.R / tap[j];
            double mid = lp[j] < 0 ? max(l, (1 - relax) * l + relax * u) : (l + u) * .5;
            sl[j] = 1. / (2 * mid);
            ct[j] = lp[j] < 0 ? mid * .5 : l * u * sl[j];
            double alpha = lp[j] * sl[j];
            if (j % 2)
                at += alpha;
            xx.axpy(alpha, g[j]);
        }
        xx.axpy(-lam, powerRow);
        int k = maxi(xx);
        lastlambda = lam;
        double t = minimizer(at, lp[1], t0, t1);
        double h = minimizer(xx[k], lp[2], 0, sqrt(H));
        double w = (lam >= 0 ? wmax : wmin);
        wcol = rowScale * (w - (H - h * h) * powerRow[k]);
        for (int j = 1; j <= N; j++) {
            double radius = j == 1 ? t
                                   : (j == 2 ? h
                                             : ct[j] + sl[j] * (b[j] + (j % 2 ? sq(t) - b[1] : R) -
                                                                (H - h * h) * g[j][k]));
            rad[j] = radius * tap[j];
        }
        double s = lp[1] * t + at * t * t;
        for (int j = 3; j <= N; j++)
            s += lp[j] * (ct[j] + sl[j] * (b[j] + (j % 2 ? -b[1] : R)));
        s += lp[2] * h + xx[k] * (h * h - H) - lam * w;
        return s;
    }

    double wp = .18, wr = .22, spl = .60;
    Result solve(State &u, int iters) {
        Result r{};
        Active &act = *u.active;
        if (!act.valid) {
            double rad[N + 1]{};
            for (int j = 1; j <= N; j++)
                rad[j] = .5 * (A[j].r + A[j].R);
            act.setup(rad);
            act.cost[Active::R] = 1;
        }
        for (int i = 1; i < D; i++) {
            int j = act.j[i];
            if (j <= 0)
                continue;
            auto &s = A[j];
            if (act.A[i][j] * s.ca + act.A[i][j + N] * s.sa < s.cd - 2.e-13) {
                act.cost[i] = 1;
            }
        }
        int it = 0;
        bool refresh = false;
        V old = u.z;
        double bestgap = -1e30;
        for (; it < iters; it++) {
            steps++;
            double h;
            V d = act.dir(h);
            if (h < 2e-10) {
                break;
            }
            auto norm = sqrt(d.dot(d));
            if (norm > 1.e13 || norm < 1e-13)
                break;
            for (int i = 1; i < D; i++)
                d[i] /= norm;
            double x[1 + N], y[1 + N], m[1 + N], v[1 + N], rad[1 + N];
            int j0 = 1;
            double worst = 1.e30;
            for (int j = 1; j <= N; j++) {
                auto &s = A[j];
                double a = d[j], b = d[j + N], t = sqrt(a * a + b * b);
                if (t < 1e-25)
                    x[j] = s.ca, y[j] = s.sa;
                else if (-a * s.ca - b * s.sa >= t * s.cd)
                    x[j] = -a / t, y[j] = -b / t;
                else {
                    double v = b * s.ca > a * s.sa ? -s.sd : s.sd;
                    x[j] = s.ca * s.cd - s.sa * v;
                    y[j] = s.sa * s.cd + s.ca * v;
                }
                m[j] = a * x[j] + b * y[j];
                v[j] = -d[2 * N + j];
                if (m[j] - v[j] < worst)
                    worst = m[j] - v[j], j0 = j;
            }
            // Compare reduced costs for angular, probability and radial columns.
            V p = pmax(d);
            double peak = d.dot(p);
            double redP = d[Active::P] - peak;
            double lam = -rowScale * d[Active::W], wcol;
            double zcol = 0, ycol = 0;
            auto bound = [&](const double *m, double *r, double &w, double &z, double &y) {
                if constexpr (hull)
                    return affine(m, r, lam, w, rowZ * d[Active::Z], z, rowY * d[Active::Y], y);
                else
                    return power(m, r, lam, w);
            };
            double redR = d[Active::R] + bound(v, rad, wcol, zcol, ycol);
            double best = min(worst, min(wp * redP, wr * redR));
            // Test an actual separating inequality before accepting the node.
            if (it % 4 == 0 || best > -1e-4) {
                double dummy[1 + N], dum;
                double z, y;
                double gap = bound(m, dummy, dum, z, y) - peak;
                if (gap > bestgap) {
                    bestgap = gap;
                    old = d;
                }
                if (gap > margin_tol) {
                    r.margin = gap;
                    r.dual = d;
                    return r;
                }
            }
            V w;
            int cho = j0;
            if (best == wp * redP) {
                cho = 0;
                for (int i = 1; i <= 2 * N; i++)
                    w[i] = -p[i];
                w[Active::P] = 1;
            } else if (best == wr * redR) {
                cho = -1;
                for (int i = 1; i <= N; i++)
                    w[2 * N + i] = -rad[i];
                w[Active::R] = 1;
                w[Active::W] = wcol;
                if constexpr (hull) {
                    w[Active::Z] = zcol;
                    w[Active::Y] = ycol;
                }
            } else {
                w[j0] = x[j0];
                w[j0 + N] = y[j0];
                w[2 * N + j0] = 1;
            }
            if (best > -5e-14 || !act.pivot(w, cho)) {
                if (refresh)
                    break;
                if (!act.invert())
                    break;
                refresh = true;
                continue;
            }
            refresh = false;
            if (act.updates > 1500) {
                if (!act.invert())
                    break;
            }
        }
        r.dual = u.z = old;
        for (int i = 1; i < D; i++) {
            int j = act.j[i];
            if (j <= 0)
                continue;
            r.z[j] += act.X[i] * act.A[i][j];
            r.z[j + N] += act.X[i] * act.A[i][j + N];
            r.mag[j] += act.X[i];
        }
        act.dir(bestgap);
        r.err = max(0., bestgap);
        if (!act.valid)
            u.active = make_shared<Active>();
        return r;
    }
    // Pick a phase with a large gap between the averaged magnitudes
    // and the magnitude of the averaged moment. Prefer low frequencies.
    int choose(const Result &r, double &gap) {
        double sc = 0;
        int idx = -1;
        gap = 0;
        for (int j = 1; j <= N; j++) {
            if (j == 2)
                continue;
            double dz = r.mag[j] - sqrt(sq(r.z[j]) + sq(r.z[j + N]));
            if (dz < 1e-14 || A[j].d < 1e-7)
                continue;
            double u = sqrt(sq(r.dual[j]) + sq(r.dual[j + N]));
            double s = dz * pow(j, -expw) * pow(u + .0001, penal);
            if (s > sc)
                idx = j, sc = s;
            gap = max(gap, dz);
        }
        if (idx < 0) {
            sc = 0;
            for (int j = 1; j <= N; j++) {
                if (j == 2 || A[j].d < 1e-6)
                    continue;
                double h = 1. - A[j].cd, s = h * pow(j, -1.7);
                if (s > sc) {
                    sc = s;
                    idx = j;
                    gap = h;
                }
            }
        }
        return idx;
    }
    bool rec(State u, int dep) {
        ++nodes;
        maxd = max<long long>(maxd, dep);

        if (nodes > limit)
            return false;
        if (u.active)
            u.active = make_shared<Active>(*u.active);
        else
            u.active = make_shared<Active>();
        auto r = solve(u, iterations);
        if (r.margin > margin_tol) {
            leaf(r);
            return true;
        }
        double gap = 0;
        int j = choose(r, gap);
        if (r.err > 1.e-8) {
            auto v = u;
            v.active = make_shared<Active>(*u.active);
            if (v.active->invert()) {
                auto h = solve(v, iterations * ((dep > 105 || r.err > 1.e-5) ? 17 : 5));
                if (h.margin > margin_tol) {
                    leaf(h);
                    return true;
                }
                if (h.err < r.err) {
                    u = v;
                    r = h;
                    j = choose(r, gap);
                }
            }
        }
        if ((j < 0 || gap < 0.003 || dep > 135 || r.err > 1.e-6) && r.err > 1.e-8) {
            State v = u;
            v.active = make_shared<Active>();
            double op = wp, orr = wr;
            wp = .1;
            wr = .14;
            r = solve(v, iterations * 80);
            wp = op;
            wr = orr;
            if (r.margin > margin_tol) {
                leaf(r);
                return true;
            }
            u = v;
            j = choose(r, gap);
        }
        if (j < 0 || gap < 1e-12 || dep >= 220)
            return false;
        Arc save = A[j];
        double a = save.a, d = save.d;
        double ph = atan2(r.z[j + N], r.z[j]),
               span = acos(min(1., hypot(r.z[j], r.z[j + N]) / max(1.e-15, r.mag[j])));
        auto old = sector[j];
        LL lo = old.l, hi = old.h;
        vector<LL> pts;
        double trg = pc[j], rel = remainder(trg - a, 2 * pi);
        double width = wref;
        if (hi - lo == turn) {
            double w = clamp(spl * span, .04, 1.45);
            w = min(max(width, w * wobble), w);
            ph = trg;
            lo = (llround((ph - w) * turn / (2 * pi)) % turn + turn) % turn;
            hi = lo + turn;
            pts = {lo, lo + llround(w * turn / pi), hi};
        } else if (abs(rel) < d * .90 && d > .4 * width) {
            double w = min(.85 * (d - abs(rel)),
                           min(.58 * d, max(width, min(.38 * d, abs(wobble) * span))));
            pts = {lo, lo + llround((d + rel - w) * turn / (2 * pi)),
                   lo + llround((d + rel + w) * turn / (2 * pi)), hi};
        } else if (d > 1.3) {
            double w = clamp(.83 * span, .07, .87);
            double o = clamp(remainder(ph - a, 2 * pi), -d + w, d - w);
            pts = {lo, lo + llround((d + o - w) * turn / (2 * pi)),
                   lo + llround((d + o + w) * turn / (2 * pi)), hi};
        } else
            pts = {lo, (lo + hi) / 2, hi};
        pts.erase(unique(pts.begin(), pts.end()), pts.end());
        if (pts.size() < 3)
            throw runtime_error("degenerate split");
        cout << "S " << j;
        for (LL k : pts)
            cout << " " << k;
        cout << "\n";
        for (unsigned i = 1; i < pts.size(); i++) {
            LL l = pts[i - 1], h = pts[i];
            sector[j] = {l, h};
            A[j].set((l + h) * (pi / turn), (h - l) * (pi / turn));

            if (!rec(u, dep + 1))
                return false;
        }
        sector[j] = old;
        A[j] = save;
        return true;
    }
    bool run() {
        cout << "B " << N << " " << M << " " << anchor << " " << llround(c * 1000000000) << " "
             << llround(t0 * 1000000) << " " << llround(t1 * 1000000) << "\n";
        init();
        if constexpr (hull)
            cout << mesh;
        else {
            cout << "W " << indexW << " " << llround(wmin * 1.e9) << " " << llround(wmax * 1.e9)
                 << " " << llround(relax * 1.e6);
            for (int j = 3; j <= N; j++)
                cout << " " << llround(lambdaPlus[j] * (1LL << 36)) << " "
                     << llround(lambdaMinus[j] * (1LL << 36));
            cout << "\n";
        }
        State u;
        u.z[1] = 1;
        bool ok = rec(u, 0);
        if (ok)
            cout << "E\n";
        cerr << (ok ? "Finished " : "Unresolved ") << leaves << " leaves, depth " << maxd << ", "
             << steps << " iterations\n";
        return ok;
    }
};

int main(int argc, char **argv) {
    if (argc != (hull ? 8 : 7)) {
        cerr << "usage: search c tlo thi wlo whi variant [mesh]\n";
        return 2;
    }
    auto ptr = make_unique<Solver>();
    auto &s = *ptr;
    s.c = stod(argv[1]);
    s.t0 = stod(argv[2]);
    s.t1 = stod(argv[3]);
    s.wmin = stod(argv[4]);
    s.wmax = stod(argv[5]);
    int variant = stoi(argv[6]);
    if (s.c < .41041 && N >= 64)
        s.indexW = -64;
    if constexpr (hull) {
        ifstream input(argv[7]);
        if (!input)
            throw runtime_error("cannot open mesh");
        s.mesh = string(istreambuf_iterator<char>(input), {});
        s.wref = .013;
        s.wobble = .44;
        if (s.t0 > .68 && s.wmin > .023) {
            s.expw = 2.1;
            s.penal = .19;
            s.spl = .59;
            s.wref = .015;
            s.wobble = .42;
        }
    } else if (s.c < .41041) {
        s.wref = .013;
        if (s.t0 == .66 && s.wmin > .03)
            s.relax = .65;
        if (N == 64)
            s.relax = s.wmin < .06 ? .66 : (s.wmin < .08 ? .63 : .62);
    }
    if (variant == 1) {
        s.relax = .60;
        s.wobble = .39;
        s.wp = .32;
        s.wr = .32;
        s.expw = 1.9;
    } else if (variant == 2) {
        s.relax = .78;
        s.wobble = .55;
        s.wref = .01;
        s.penal = .15;
    }
    ios::sync_with_stdio(false);
    cerr.tie(nullptr);
    return !s.run();
}
