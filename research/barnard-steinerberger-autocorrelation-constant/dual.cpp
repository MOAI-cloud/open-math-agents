// Floating point proposals for the D leaves of the 96-frequency proof.
// A successful exit does not certify anything. See check.py and arb_check.py.
// Requires the FFTW3 double-precision library. Build from run.py.
#include <algorithm>
#include <climits>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <numbers>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr double pi = numbers::pi;

// Subset of the FFTW3 C interface, so a runtime installation suffices.
extern "C" {
struct fftw_plan_s;
using Plan = fftw_plan_s *;
Plan fftw_plan_dft_c2r_1d(int, double (*)[2], double *, unsigned);
void fftw_execute(const Plan);
void fftw_destroy_plan(Plan);
}

double sq(double x) { return x * x; }
using DF = double;
constexpr int N = DEG, M = GRID, D = 3 * N + 8;
template <int n> struct alignas(64) Vec {
    DF d[n]{};
    DF &operator[](int i) { return d[i]; }
    DF operator[](int i) const { return d[i]; }
    void clear() { memset(d, 0, sizeof d); }
    DF dot(const Vec &x) const {
        DF u = 0;
        for (int i = 0; i < n; ++i)
            u += d[i] * x[i];
        return u;
    }
    void axpy(DF a, const Vec &x) {
        for (int i = 0; i < n; ++i)
            d[i] += a * x[i];
    }
    DF high() const {
        DF u = -1e30;
        for (int i = 0; i < n; ++i)
            u = max(u, d[i]);
        return u;
    }
};
using V = Vec<D>;
using G = Vec<M>;
struct Arc {
    DF a = 0, d = pi;
    DF ca, sa, cd, sd;
    int kind;
    void set(DF a0, DF d0) {
        a = remainder(a0, 2 * pi);
        d = d0;
        ca = cos(a);
        sa = sin(a);
        cd = cos(d);
        sd = sin(d);
        kind = d > pi - 1e-10 ? 2 : (d > pi / 2 ? 1 : 0);
    }
};
// Columns are the weights on the two grids and on the two scalar meshes.
// The last free variable fs is a common artificial slack. An active face
// is a sparse row f with the convention f * column >= 0. The first
// four rows are the unit-mass constraints. Only nonbasic slacks and
// basic weights enter the dense inverse.
constexpr int fw = 4 * N + 1, fz = fw + 1, fy = fw + 2, fp = fw + 3, frad = fw + 4,
              ft = fw + 5, fh = fw + 6, fs = fw + 7;
constexpr int dims = fs + 1, lim = 3 * N + 24, slot = 4;
using Full = Vec<dims>;
using Vect = Vec<lim>;
struct Ray {
    int k;
    DF a, b = 0, c = 0, d = 0, w = 1, rho = 0;
    DF test(const Full &x) const {
        if (k > N)
            return a * x[k] + b * x[frad] - w * x[fs];
        return a * x[k] + b * x[k + N] + c * x[k + 2 * N] + d * x[k + 3 * N] - w * x[fs] +
               rho * x[frad];
    }
    void add(Full &x, DF f) const {
        x[k] += a * f;
        x[fs] -= w * f;
        if (k > N) {
            x[frad] += b * f;
            return;
        }
        x[k + N] += b * f;
        x[k + 2 * N] += c * f;
        x[k + 3 * N] += d * f;
        x[frad] += rho * f;
    }
};
// Q is the inverse of the active submatrix. Adding or removing a
// face changes its size. A negative basic weight instead requires a
// column pivot. Both kinds of changes preserve dual feasibility in
// exact arithmetic. Roundoff here can only spoil the search.
struct Basis {
    Full X[lim], mean;
    Vect Q[lim], mass;
    Ray faces[lim];
    DF factor = 1.;
    int count = 0, since = 0;
    int ind[lim];
    Basis() {}
    Basis(const Basis &b) : mean(b.mean), mass(b.mass), count(b.count), since(b.since) {
        factor = b.factor;
        for (int i = 0; i < count; i++) {
            X[i] = b.X[i];
            faces[i] = b.faces[i];
            ind[i] = b.ind[i];
            memcpy(Q[i].d, b.Q[i].d, sizeof(DF) * count);
        }
    }
    void refresh() {
        mean.clear();
        for (int i = 0; i < count; i++) {
            mass[i] = Q[i][0] + Q[i][1] + Q[i][2] + Q[i][3];
            mean.axpy(mass[i], X[i]);
        }
    }
    bool invert() {
        alignas(64) Vect A[lim];
        int n = count;
        for (int i = 0; i < n; i++) {
            auto &r = faces[i];
            for (int j = 0; j < n; j++)
                A[i][j] = r.test(X[j]);
            Q[i].clear();
            Q[i][i] = 1;
        }
        for (int i = 0; i < n; i++) {
            int k = i;
            for (int j = i + 1; j < n; j++)
                if (abs(A[j][i]) > abs(A[k][i]))
                    k = j;
            if (abs(A[k][i]) < 3.e-13)
                return false;
            if (k != i) {
                swap(A[k], A[i]);
                swap(Q[k], Q[i]);
            }
            DF v = 1. / A[i][i];
            for (int j = 0; j < n; j++) {
                A[i][j] *= v;
                Q[i][j] *= v;
            }
            for (int j = 0; j < n; j++)
                if (j != i) {
                    DF w = A[j][i];
                    if (w == 0.)
                        continue;
                    for (int l = 0; l < n; l++)
                        A[j][l] -= w * A[i][l], Q[j][l] -= w * Q[i][l];
                }
        }
        refresh();
        since = 0;
        return true;
    }
    Full dual() const {
        Full d;
        d[fs] = 1;
        for (int j = 0; j < count; j++)
            faces[j].add(d, -Q[slot][j]);
        return d;
    }
    Full direction(int out, const Ray &f, Vect &v) const {
        int n = count;
        Full e;
        if (out >= 0)
            v = Q[out];
        else {
            f.add(e, 1.);
            for (int i = 0; i < n; i++) {
                DF w = f.test(X[i]);
                for (int j = 0; j < n; j++)
                    v[j] += w * Q[i][j];
            }
        }
        for (int j = 0; j < n; j++)
            faces[j].add(e, -v[j]);
        return e;
    }
    bool pivot(const Full &y, int id, int sl, int out, const Ray &f, Vect &p) {
        int n = count;
        Vect v, z;
        Full dir = y;
        if (sl < 0)
            for (int j = 0; j < n; j++)
                v[j] = faces[j].test(y);
        for (int j = 0; j < n; j++) {
            DF s = 0.;
            if (sl >= 0)
                s = -Q[j][sl];
            else
                for (int i = 0; i < n; i++)
                    s += v[i] * Q[j][i];
            z[j] = s;
            if (out < 0)
                dir.axpy(-s, X[j]);
        }
        if (out >= 0) {
            if (!(abs(z[out]) > 1.e-13))
                return false;
            DF sc = 1. / z[out];
            if (sl < 0) {
                X[out] = y;
                ind[out] = id;
                for (int j = 0; j < n; j++)
                    Q[out][j] *= sc;
                for (int i = 0; i < n; i++)
                    if (i != out) {
                        DF u = z[i];
                        for (int j = 0; j < n; j++)
                            Q[i][j] -= u * Q[out][j];
                    }
            } else {
                if (n <= slot + 1)
                    return false;
                for (int i = 0; i < n; i++)
                    if (i != out) {
                        DF u = z[i] * sc;
                        for (int j = 0; j < n; j++)
                            Q[i][j] -= u * Q[out][j];
                        Q[i][sl] = Q[i][n - 1];
                    }
                faces[sl] = faces[n - 1];
                if (out != n - 1) {
                    X[out] = X[n - 1];
                    Q[out] = Q[n - 1];
                    ind[out] = ind[n - 1];
                }
                --count;
            }
        } else {
            DF change = f.test(dir);
            if (!(change > 1.e-13))
                return false;
            if (sl < 0) {
                if (n >= lim - 1)
                    return false;
                for (int j = 0; j < n; j++)
                    Q[n][j] = -p[j] / change;
                Q[n][n] = 1. / change;
                X[n] = y;
                ind[n] = id;
                for (int i = 0; i < n; i++) {
                    Q[i][n] = 0;
                    for (int j = 0; j <= n; j++)
                        Q[i][j] -= z[i] * Q[n][j];
                }
                faces[n] = f;
                ++count;
            } else {
                p[sl] = -1.;
                for (int i = 0; i < n; i++) {
                    Q[i][sl] = 0;
                    DF m = z[i] / change;
                    for (int j = 0; j < n; j++)
                        Q[i][j] += m * p[j];
                }
                faces[sl] = f;
            }
        }
        since++;
        refresh();
        return true;
    }
};
struct State {
    shared_ptr<Basis> active;
};
struct Result {
    V z, dual, mag, rm;
    DF margin, err;
    int it;
};
struct Solver {
    // Approximate phases of the one-atom construction for branch placement.
    static constexpr double phase[] = {0,
                                       0.91566813625,
                                       0.30035633531,
                                       -0.44895839532,
                                       0.15082380031,
                                       -0.10527738158,
                                       -0.11795672603,
                                       0.14537712318,
                                       -0.10079041511,
                                       -0.019317855445,
                                       0.10892466058,
                                       -0.090674642031,
                                       0.028617184794,
                                       0.061378033184,
                                       -0.076095542557,
                                       0.050468290457,
                                       0.0152621758,
                                       -0.056639563275,
                                       0.056282519832,
                                       -0.019132310686,
                                       -0.033270446892,
                                       0.0519250276,
                                       -0.038021069393,
                                       -0.0089509609081,
                                       0.040690281331,
                                       -0.04335134859,
                                       0.01233736205,
                                       0.024669962613,
                                       -0.039329830893,
                                       0.027118900268,
                                       0.0063655831107,
                                       -0.029780528859,
                                       0.033651679411,
                                       -0.010706053297,
                                       -0.017341733817,
                                       0.032317286977,
                                       -0.022974650426,
                                       -0.0039047290713,
                                       0.025060080643,
                                       -0.028359253734,
                                       0.0086929415563,
                                       0.014367775211,
                                       -0.026956413548,
                                       0.018447240469,
                                       0.0025554301515,
                                       -0.020501298576,
                                       0.023601772708,
                                       -0.0083583930813,
                                       -0.011299880063,
                                       0.023344656616,
                                       -0.016574138323,
                                       -0.001424016275,
                                       0.018234064063,
                                       -0.020702764239,
                                       0.007535212176,
                                       0.0099919094624,
                                       -0.020196544125,
                                       0.014341883316,
                                       0.00079195880622,
                                       -0.015604069396,
                                       0.017998619726,
                                       -0.0074508811037,
                                       -0.0083734358669,
                                       0.017887167237,
                                       -0.013400008031,
                                       -0.00032047336755,
                                       0.014092818588,
                                       -0.016279313205,
                                       0.0069095983653,
                                       0.0075937744044,
                                       -0.015813035991,
                                       0.012138469069,
                                       4.5837730565e-05,
                                       -0.012270365701,
                                       0.014685955678,
                                       -0.0067795793865,
                                       -0.0065074195444,
                                       0.014297301393,
                                       -0.011550001542,
                                       0.00016123104053,
                                       0.011138716308,
                                       -0.013610939262,
                                       0.006286056447,
                                       0.0058726372738,
                                       -0.012909463758,
                                       0.01066281784,
                                       -0.00034705764072,
                                       -0.0098180091248,
                                       0.012591812599,
                                       -0.0061115408106,
                                       -0.005025398586,
                                       0.011932290407,
                                       -0.010175425101,
                                       0.00051521988952,
                                       0.0090076628338,
                                       -0.011822165024,
                                       0.0056908737063};
    static_assert(N <= 96 && N >= 80 && M > 2 * N && M % 2 == 0);
    DF wref = 0, wobble = .2, shape = 0, pc[N + 1];
    using LL = long long;
    struct Sector {
        LL l, h;
    };
    Sector sector[N + 1];
    LL turn;
    long long weakest = LLONG_MAX;
    void leaf(const Result &r) {
        cout << "D ";
        cout << llround(lastlambda * (1LL << 58)) << " " << llround(lastzeta * (1LL << 50))
             << " " << llround(lastnu * (1LL << 46));
        for (int i = 1; i <= 2 * N; i++)
            cout << " " << llround(r.dual[i] * (1LL << 42));
        cout << "\n";
        for (int j = 3; j <= N; j++)
            cout << " " << llround(ll[j] * (1LL << 42)) << " "
                 << llround(uu[j] * (1LL << 42));
        cout << "\n";
        weakest = min(weakest, llround(r.margin * 1.e12));
        leaves++;
    }
    alignas(64) mutable double fr[M / 2 + 1][2]{};
    mutable G inv;
    Plan plan;
    Solver() {
        // FFTW_ESTIMATE | FFTW_PRESERVE_INPUT
        plan = fftw_plan_dft_c2r_1d(M, fr, inv.d, 64 | 16);
        if (!plan)
            throw runtime_error("FFT initialization failed");
    }
    ~Solver() { fftw_destroy_plan(plan); }
    string mesh;
    G F[D];
    DF tap[N + 1], b[N + 1], R, H;
    Arc A[N + 1];
    DF L = 2.79631, c = .41073, t0 = .679, t1 = .682, penal = .2, expw = 2.4;
    int passi = 1500, limit = 250000;
    long long nodes = 0, leaves = 0, steps = 0, converged = 0, pend = 0, maxd = 0;
    vector<int> path;

    double start;
    int anchor = 8;
    DF margin_tol = 2e-9;
    double now() { return (double)clock() / CLOCKS_PER_SEC; }
    void init() {
        start = now();
        R = 1 - 2 * c;
        for (int j = 0; j <= N; j++) {
            double f = 2 * pi * j / L;
            b[j] = j == 0 ? 2 * c : 2 * c * sin(f) / f;
            int l = M - N - 1;
            double a = pi / (l + 2);
            tap[j] = ((1. - (j + 1.) / (l + 2)) * cos(j * a) +
                      sin((j + 1) * a) / sin(a) / (l + 2));
            for (int k = 0; k < M; k++) {
                if (j == 0)
                    F[0][k] = 1 / sqrt(2.);
                else
                    F[j][k] = cos(2 * pi * j * k / M), F[j + N][k] = sin(2 * pi * j * k / M);
            }
        }
        H = R + b[2];
        t1 = min(t1, sqrt(b[1] + R));
        for (int j = 3; j <= N; j += 2)
            t0 = max(t0, sqrt(max(0., b[1] - b[j] - (j * j - 1) * .25 * H)));
        if (t0 > t1 + 1e-13)
            throw runtime_error("invalid t");
        for (int j = 1; j <= N; j++) {
            A[j].set(0, pi);
        }
        A[1].set(pi / (2 * anchor), pi / (2 * anchor));
        A[anchor].set(0, 0);
        setup();
        restrictW();
        turn = (1LL << 36) * anchor;
        DF dif = remainder(phase[1] * anchor - phase[anchor], 2 * pi) / anchor;
        DF ss = dif > 0 ? 1. : -1.;
        for (int j = 1; j <= N; j++)
            pc[j] = remainder(ss * (phase[j] - j * (phase[1] - dif)), 2 * pi);
        for (int j = 1; j <= N; j++)
            sector[j] = {0, turn};
        sector[1] = {0, turn / (2 * anchor)};
        sector[anchor] = {0, 0};
    }
    static constexpr int K = M / 2 + 1;
    Vec<K> g[N + 1], Gavg;
    void setup() {
        for (int k = 0; k < K; k++) {
            g[1][k] = 1;
            for (int j = 2; j <= N; j++)
                g[j][k] = 2 * g[j - 1][k] - g[j - 2][k] + 2 * F[j - 1][k] / tap[j - 1];
            int n = 0;
            for (int j = 2; j <= N; j += 2) {
                if (j < 10 || j > -indexW)
                    continue;
                Gavg[k] += g[j][k];
                n++;
            }
            if (n > 0)
                Gavg[k] /= n;
        }
    }
    template <int n> static int maxi(const Vec<n> &x) {
        DF maxv = x.high();
        for (int k = 0; k < n; k++)
            if (x[k] == maxv)
                return k;
        return -1;
    }
    static DF minimizer(DF a, DF b, DF l, DF h) {
        if (a <= 0)
            return (h + l) * a + b < 0 ? h : l;
        return clamp(-b / (2 * a), l, h);
    }
    int indexW = -64;
    DF wmin = .0, wmax = .03;
    mutable DF lastlambda = 0;

    // Magnitudes used only to place splits. The mesh supplies actual tangents.
    static constexpr double target[] = {1,
                                        0.68113667677,
                                        0.011912024074,
                                        0.48090664757,
                                        0.46349756411,
                                        0.32198607,
                                        0.47032153897,
                                        0.41237175815,
                                        0.36646834984,
                                        0.45535912203,
                                        0.38615529344,
                                        0.3886730292,
                                        0.4389696832,
                                        0.37374089528,
                                        0.40332518098,
                                        0.42362449269,
                                        0.37199029988,
                                        0.41358694864,
                                        0.41066670797,
                                        0.37750789505,
                                        0.41966910396,
                                        0.40041965603,
                                        0.38644675546,
                                        0.42127089505,
                                        0.39283924593,
                                        0.39569233048,
                                        0.41870274725,
                                        0.38807396341,
                                        0.4034623043,
                                        0.41315822132,
                                        0.38646198455,
                                        0.40908017051,
                                        0.40636029358,
                                        0.38806246305,
                                        0.41240679793,
                                        0.39995308112,
                                        0.39223983662,
                                        0.41342817595,
                                        0.39504737413,
                                        0.39772252447,
                                        0.4122031169,
                                        0.39214128606,
                                        0.40307903593,
                                        0.40904741926,
                                        0.39131718839,
                                        0.40721859816,
                                        0.40467633593,
                                        0.39243517837,
                                        0.40960620213,
                                        0.40011057724,
                                        0.39515767556,
                                        0.41017506804,
                                        0.39636744737,
                                        0.39888651334,
                                        0.40912265626,
                                        0.39413442295,
                                        0.40279742314,
                                        0.40677971739,
                                        0.39362685386,
                                        0.40603955014,
                                        0.40360381992,
                                        0.39466888394,
                                        0.40799193825,
                                        0.40020577811,
                                        0.39686725466,
                                        0.40841722857,
                                        0.3972865124,
                                        0.39973184458,
                                        0.40744395007,
                                        0.39545638013,
                                        0.40271612354,
                                        0.4054341068,
                                        0.39503477372,
                                        0.40525327799,
                                        0.40284727814,
                                        0.39596479214,
                                        0.40685168043,
                                        0.40016892415,
                                        0.39788989543,
                                        0.40722663877,
                                        0.39788295662,
                                        0.40031697408,
                                        0.40638667402,
                                        0.39642267094,
                                        0.40275336247,
                                        0.40461483216,
                                        0.39607104182,
                                        0.40477060654,
                                        0.40235823643,
                                        0.39685851934,
                                        0.40602893133,
                                        0.40009461663,
                                        0.39853924555,
                                        0.4063142537,
                                        0.39823942718,
                                        0.40067693462,
                                        0.40559474988};

    static constexpr int J = K + 1;
    Vec<J> plus[N + 1], minus[N + 1], zz, ww, yy;
    double rowScale = 4, rowZ = 64, beta = 12, rowY = 135, eta = 3;
    double radius[N + 1];
    int lower[N + 1]{}, upper[N + 1]{};
    mutable double ll[N + 1], uu[N + 1];
    bool constrained(int j) const { return lower[j] > 0 || upper[j] < 1000000000; }
    unsigned dmin = 23;
    double ratioW = .07, scaleW = 1., focus = .004;
    int rbranch = 0;
    mutable double lastzeta, lastnu;
    void restrictW() {
        DF Dmax = b[1] + R - sq(t0);
        ifstream in(mesh);
        string tag;
        long long idx, w0, w1, dummy, b0, e0;
        in >> tag >> idx >> w0 >> w1 >> dummy >> b0 >> e0 >> dummy;
        if (!in || tag != "A" || idx != -64 || w0 != llround(wmin * 1e9) ||
            w1 != llround(wmax * 1e9))
            throw runtime_error("wrong mesh");
        beta = b0 * 1e-6;
        eta = e0 * 1e-6;
        for (int k = 0; k < K; k++)
            if (Gavg[k] + beta * g[2][k] + eta < .01)
                throw runtime_error("invalid envelope");
        for (int j = 3; j <= N; j++) {
            long long v;
            if (!(in >> v) || v <= 0 || v > 1000000000)
                throw runtime_error("bad tangent");
            radius[j] = v / 1.e9;
        }
        for (int j = 3; j <= N; j++) {
            upper[j] = 1000000000;
            double r = radius[j];
            int nc = 0;
            in >> nc;
            if (nc < 2 || nc > 200)
                throw runtime_error("invalid hull");
            long long grid[201], weights[200][5];
            for (int t = 0; t < nc; t++)
                in >> grid[t];
            for (int t = 1; t < nc; t++)
                for (int l = 0; l < 5; l++)
                    in >> weights[t][l];
            if (!in)
                throw runtime_error("short mesh");
            for (int i = 0; i < J; i++) {
                int k = i;
                DF x = k == K ? 0
                              : (wmax + beta * H + eta * Dmax) /
                                    (Gavg[k] + beta * g[2][k] + eta);
                DF comp = k == K ? 0 : x * Gavg[k], z = k == K ? 0 : x * g[2][k];
                DF rr = b[j] + R - (k == K ? 0 : x * g[j][k]);
                DF cost = (rr + r * r) / (2 * r), val = cost;
                double f[5] = {1 - comp / wmax, (comp - wmin) / wmax, 1 - z / H, 1 - x / Dmax,
                               (x - max(0., b[1] + R - sq(t1))) / Dmax};
                for (int t = 1; t < nc; t++) {
                    double h = grid[t - 1] * 1.e-7, u = grid[t] * 1.e-7;
                    double y = (rr + h * u) / (h + u);
                    for (int l = 0; l < 5; l++)
                        y -= f[l] * weights[t][l] * 1.e-10;
                    val = min(val, y);
                }
                plus[j][i] = val * tap[j];
                minus[j][i] = cost * tap[j];
                yy[i] = x;
                zz[i] = k == K ? 0 : x * g[2][k];
                ww[i] = comp;
            }
        }
    }
    // Minimize over the radial intervals as in (6).
    DF power(const DF *m, DF lam, DF ze, DF nu, const Full *d) const {
        Vec<J> v;
        DF gain = 0;
        for (int j = 3; j <= N; j++) {
            if (!d) {
                ll[j] = -max(0., m[j]);
                uu[j] = -min(0., m[j]);
            } else {
                ll[j] = min(0., (*d)[2 * N + j]);
                uu[j] = (*d)[3 * N + j];
                DF z = radius[j], w = uu[j] / (2 * z), p = m[j] + ll[j];
                DF x = minimizer(w, p, lower[j] * 1.e-9, upper[j] * 1.e-9);
                gain += tap[j] * (w * (sq(x) + sq(z)) + p * x);
            }
            if (ll[j] != 0.)
                v.axpy(-ll[j], plus[j]);
            if (uu[j] != 0.)
                v.axpy(-uu[j], minus[j]);
        }

        v.axpy(lam, ww);
        v.axpy(ze, zz);
        v.axpy(nu, yy);
        DF mn = 1.e30;
        for (int z = 0; z < J; z++)
            mn = min(mn, v[z]);
        int i = 0;
        while (i < J - 1 && v[i] > mn)
            i++;
        DF h = minimizer(ze, m[2] * tap[2], 0, sqrt(H));
        DF t = minimizer(nu, m[1] * tap[1], t0, t1);
        DF w = lam >= 0 ? wmax : wmin;
        lastlambda = lam;
        lastzeta = ze;
        lastnu = nu;
        return gain + v[i] + ze * (h * h - H) + m[2] * h * tap[2] + nu * (t * t - b[1] - R) +
               m[1] * t * tap[1] - lam * w;
    }
    // Dynamic low-dimensional active constraint solver.
    int simple_fail = 0, reinv = 0;
    DF spl = .6;
    long long dyn = 0;
    void transform(const Full &d) const {
        for (int j = 1; j <= N; j++)
            fr[j][0] = d[j], fr[j][1] = -d[j + N];
        fftw_execute(plan);
    }
    Full ppick(const Full &d) const {
        transform(d);
        int k = maxi(inv);
        Full p;
        for (int j = 1; j <= 2 * N; j++)
            p[j] = F[j][k];
        p[fp] = 1;
        return p;
    }
    // Select a separator; its rounded coefficients are checked later.
    bool score(Full d, Result &r, DF &bestgap) const {
        for (int i = fp; i <= fs; i++)
            d[i] = 0.;
        DF z = 1. / max(1.e-27, sqrt(d.dot(d)));
        for (int j = 1; j < dims; j++)
            d[j] *= z;
        auto p = ppick(d);
        V a;
        DF m[N + 1];
        for (int j = 1; j <= 2 * N; j++)
            a[j] = d[j];
        for (int j = 1; j <= N; j++) {
            const auto &s = A[j];
            DF x = d[j] * s.ca + d[j + N] * s.sa, y = d[j + N] * s.ca - d[j] * s.sa;
            DF t = sqrt(x * x + y * y);
            m[j] = -x >= t * s.cd ? -t : x * s.cd - abs(y) * s.sd;
        }

        auto step = [&](const Full *f) {
            return power(m, -d[fw] * rowScale, -d[fz] * rowZ, -d[fy] * rowY, f) - p.dot(d);
        };
        DF gap = step(&d);
        if (gap <= margin_tol)
            gap = max(gap, step(nullptr));

        if (gap > bestgap) {
            bestgap = gap;
            r.dual = a;
        }
        if (gap > margin_tol) {
            r.margin = gap;
            r.dual = a;
            return true;
        }
        return false;
    }
    static constexpr int np = 65, nh = 257, ti = M + J, hi = ti + np, oi = hi + nh, cols = oi;
    using Costs = Vec<cols>;
    DF scalar(int i) const {
        if (i < hi)
            return t0 + (t1 - t0) * (i - ti) / (np - 1);
        return sqrt(H) * (i - hi) / (nh - 1);
    }
    Full point(int i) const {
        Full x;
        if (i < M) {
            for (int j = 1; j <= 2 * N; j++)
                x[j] = F[j][i];
            x[fp] = 1;
        } else if (i < ti) {
            i -= M;
            x[frad] = 1;
            for (int j = 3; j <= N; j++) {
                x[2 * N + j] = plus[j][i];
                x[3 * N + j] = minus[j][i];
            }
            x[fw] = rowScale * ww[i];
            x[fz] = rowZ * (zz[i] - H);
            x[fy] = rowY * (yy[i] - b[1] - R);

        } else if (i < hi) {
            DF t = scalar(i);
            x[ft] = 1;
            x[fy] = rowY * t * t;
            x[2 * N + 1] = x[3 * N + 1] = t * tap[1];
        } else if (i < oi) {
            DF h = scalar(i);
            x[fh] = 1;
            x[fz] = rowZ * h * h;
            x[2 * N + 2] = x[3 * N + 2] = h * tap[2];
        }
        return x;
    }
    void levels(const Full &d, Costs &v) const {
        transform(d);
        for (int i = 0; i < M; i++)
            v[i] = .5 * inv[i] + d[fp];
        Vec<J> q;
        for (int j = 3; j <= N; j++) {
            if (d[j + 2 * N] != 0.)
                q.axpy(d[j + 2 * N], plus[j]);
            if (d[j + 3 * N] != 0.)
                q.axpy(d[j + 3 * N], minus[j]);
        }
        q.axpy(d[fw] * rowScale, ww);
        q.axpy(d[fz] * rowZ, zz);
        q.axpy(d[fy] * rowY, yy);

        DF k = d[frad] - d[fz] * rowZ * H - d[fy] * rowY * (b[1] + R);
        for (int i = 0; i < J; i++)
            v[i + M] = q[i] + k;
        for (int i = ti; i < hi; i++) {
            DF t = scalar(i);
            v[i] = d[ft] + (d[2 * N + 1] + d[3 * N + 1]) * tap[1] * t + d[fy] * rowY * t * t;
        }
        for (int i = hi; i < oi; i++) {
            DF h = scalar(i);
            v[i] = d[fh] + (d[2 * N + 2] + d[3 * N + 2]) * tap[2] * h + d[fz] * rowZ * h * h;
        }
    }
    double wtm = 2.;
    double decr = .00002, coeff = .85;
    double harr = 1.5e-11, eps = 4.e-10, smt = 3.e-9;
    int nref = 400, ren = 60;
    Costs ran;
    DF pert = 2.4e-5, ppow = .7;
    double scal = .06;
    int pol = 125;
    Vect lamb;
    // A tiny reproducible cost perturbation breaks ties. Before submitting
    // a leaf, score() recomputes the true bound without that perturbation.
    void cold(Basis &a) {
        Ray f{fp, 0., 0., 0., 0., 1.};
        std::mt19937_64 rnd(123);
        for (int i = 0; i < cols; i++) {
            DF r = generate_canonical<double, 53>(rnd);
            ran[i] = -pert * pow(r, ppow) * (i >= ti ? scal : 1.);
        }
        ran[0] = ran[ti - 1] = ran[hi - 1] = ran[oi - 1] = 0.;
        Costs z = ran;
        int end[] = {0, M, ti, hi, oi};
        for (int i = 0; i < slot; i++) {
            int k = max_element(z.d + end[i], z.d + end[i + 1]) - z.d;

            a.ind[i] = k;
            a.X[i] = point(k);
            a.faces[i] = {fp + i, 1., 0., 0., 0., 0.};
        }
        a.X[slot].clear();
        a.X[slot][fs] = 1;
        a.ind[slot] = -1;
        a.faces[slot] = f;
        a.count = slot + 1;
        if (!a.invert())
            throw runtime_error("setup");
    }
    // Separate violated angular chords, interval bounds and tangents
    // to the upper bound on the magnitude.
    Ray violate(const Full &u, DF &bad) const {
        bad = 0.;
        Ray r{};
        auto test = [&](Ray h, DF wt = 1.) {
            DF z = h.test(u) * wt;
            if (z < bad)
                bad = z, r = h;
        };
        test({fp, 0., 0., 0., 0., 1.});
        test({fw, 1., -rowScale * wmin, 0., 0., 1.});
        test({fw, -1., rowScale * wmax, 0., 0., 1.});
        for (int l = fz; l <= fy; l++) {
            test({l, 1., 0., 0., 0., 1.});
            test({l, -1., 0., 0., 0., 1.});
        }
        for (int j = 1; j <= N; j++) {
            const auto &s = A[j];
            DF v = 1.;
            if (s.kind != 2) {
                if (s.cd >= 0)
                    test({j, s.ca, s.sa, -s.cd, 0., v});
                else
                    test({j, s.ca, s.sa, 0., -s.cd, v});
                if (s.cd > 0) {
                    for (auto sign : {-1., 1.})
                        test({j, s.ca * s.sd - sign * s.sa * s.cd,
                              s.sa * s.sd + sign * s.ca * s.cd, 0., 0., v});
                }
            }
            DF x = u[j], y = u[j + N], mag = sqrt(x * x + y * y),
               e = u[3 * N + j] - mag - v * u[fs];
            if (e < bad && mag > 1.e-13) {
                bad = e;
                r = {j, -x / mag, -y / mag, 0., 1., v};
            }
            if (j >= 3) {
                DF z = radius[j], l = lower[j] * 1.e-9, h = upper[j] * 1.e-9;
                if (constrained(j)) {
                    test({j, 0., 0., 0., 1., v, -tap[j] * (sq(l) + sq(z)) / (2 * z)}, scaleW);
                    test({j, 0., 0., 0., -1., v, tap[j] * (sq(h) + sq(z)) / (2 * z)}, scaleW);
                    if (s.kind == 0) {
                        DF sc = -s.cd / (l + h);
                        test({j, s.ca, s.sa, 0., 2 * z * sc, v,
                              sc * tap[j] * (l * h - sq(z))});
                    }
                }
                if (mag > 1.e-12) {
                    DF t = mag / tap[j];
                    DF p = clamp(t, .07, 1.);
                    test({j, -x / mag, -y / mag, 0., z / p, v,
                          tap[j] * (sq(p) - sq(z)) / (2 * p)});
                }
            }
        }
        return r;
    }
    Full dir(const Basis &a) {
        int n = a.count;
        lamb = a.Q[slot];
        for (int i = 0; i < n; i++)
            if (i != slot) {
                double r = ran[a.ind[i]] * a.factor;
                for (int j = 0; j < n; j++)
                    lamb[j] += r * a.Q[i][j];
            }
        Full d;
        d[fs] = 1;
        for (int j = 0; j < n; j++)
            a.faces[j].add(d, -lamb[j]);
        return d;
    }
    // Two-pass-style ratio selection with a small tolerance for ties.
    bool ratios(const Basis &a, const Vect &v, const Costs &d, Costs &e, int &col, int &sl,
                DF &step) const {
        int n = a.count;
        col = sl = -1;
        DF alpha = 1.e30, size = 0;
        for (int i = 0; i < n; i++)
            if (i != slot)
                e[a.ind[i]] = 0;
        auto test = [&](DF rem, DF slope, int i, int j) {
            if (slope < eps || rem > alpha * slope)
                return;
            DF s = (max(0., rem) + harr * a.factor) / slope;
            if (s < alpha || (rem <= alpha * slope && slope > size)) {
                alpha = min(alpha, s);
                size = slope;
                step = rem / slope;
                col = i;
                sl = j;
            }
        };
        for (int i = slot; i < n; i++)
            test(-lamb[i], v[i], -1, i);
        int m = cols;
        for (int i = 0; i < m; i++)
            if (e[i] >= eps)
                test(-d[i], e[i], i, -1);
        return size > 0.;
    }
    // Try primal pivots on the active faces at the original costs.
    bool polish(const Basis &a, Result &r, DF &best, int num) {
        if (score(a.dual(), r, best))
            return true;
        Basis t(a);
        for (int cnt = 0; cnt < num; cnt++) {
            Full d = t.dual();
            if (cnt && score(d, r, best))
                return true;
            int n = t.count;
            DF v = 1.e-10;
            int sl = -1, k = -1;
            for (int i = slot; i < n; i++)
                if (t.Q[slot][i] > v)
                    v = t.Q[slot][i], sl = i;
            Costs p;
            levels(d, p);
            for (int i = 0; i < n; i++)
                if (i != slot)
                    p[t.ind[i]] = 0.;
            for (int i = 0, m = cols; i < m; i++)
                if (p[i] > v)
                    v = p[i], k = i, sl = -1;
            if (sl < 0 && k < 0)
                break;
            Full y = sl < 0 ? point(k) : Full{};
            Vect col, z;
            if (sl < 0)
                for (int j = 0; j < n; j++)
                    col[j] = t.faces[j].test(y);
            DF thr = 1e40, ss = 0.;
            int out = -1;
            for (int i = 0; i < n; i++)
                if (i != slot) {
                    DF s = 0.;
                    if (sl >= 0)
                        s = -t.Q[i][sl];
                    else
                        for (int j = 0; j < n; j++)
                            s += col[j] * t.Q[i][j];
                    if (s < 2.e-10)
                        continue;
                    DF w = t.mass[i], q = (max(0., w) + 1.e-11) / s;
                    if (q < thr || (w <= thr * s && s > ss)) {
                        out = i;
                        thr = min(thr, q);
                        ss = s;
                    }
                }
            if (out < 0 || t.mass[slot] + v * thr >= -1.e-11)
                return false;
            if (!t.pivot(y, k, sl, out, {}, z))
                return false;
            ++steps;
            dyn += n;
        }
        return false;
    }
    Result solve(State &u, int iters, int dep) {
        if (!u.active)
            u.active = make_shared<Basis>();
        else if (!u.active.unique())
            u.active = make_shared<Basis>(*u.active);
        Basis &a = *u.active;
        if (a.count == 0)
            cold(a);
        if (a.since >= 250 && a.mass[slot] < -.000005) {
            a.invert();
            reinv++;
        }
        Result r{};
        DF bad = 0, best = -1e30;
        DF tol = smt + decr * pow(coeff, dep);
        Costs d, e;
        Full u0;
        int it = 0;
        bool update = true;
        int skip = 0;
        for (; it < iters; it++) {
            u0 = dir(a);
            if (update || it % ren == 0) {
                levels(u0, d);
                d.axpy(a.factor, ran);
                update = false;
            }
            if (a.mass[slot] < -1.e-10 && (skip == 0 || it % 6 == 0)) {
                skip++;
                if (score(u0, r, best)) {
                    r.it = it;
                    return r;
                }
            }
            auto f = violate(a.mean, bad);
            int out = -1;
            int n = a.count;
            DF rt = 0;
            for (int i = 0; i < n; i++)
                if (i != slot && a.mass[i] < -tol) {
                    DF t = 1.;
                    for (int k = 0; k < n; k++)
                        t += sq(a.Q[i][k]);
                    if (a.mass[i] * a.mass[i] > rt * t)
                        rt = sq(a.mass[i]) / t, out = i;
                }
            Vect p;
            Full w;
            if (bad < -tol) {
                w = a.direction(-1, f, p);
                DF t = 1.;
                for (int i = 0; i < n; i++)
                    t += sq(p[i]);
                if (sq(bad) >= rt * t * sq(wtm))
                    out = -1;
            }
            if (out >= 0) {
                bad = a.mass[out];
                w = a.direction(out, f, p);
            }
            if (bad >= -tol) {
                bad = 0;
                ++converged;
                if (score(u0, r, best)) {
                    r.it = it;
                    return r;
                }
                if (a.mass[slot] < -1.e-10 && pol && polish(a, r, best, pol)) {
                    r.it = it;
                    return r;
                }
                break;
            }
            steps++;
            dyn += a.count;

            levels(w, e);
            int k, sl;
            DF step = 0;
            bool limok = ratios(a, p, d, e, k, sl, step);
            if (out >= 0)
                e[a.ind[out]] = -1.;
            if (!limok && score(w, r, best)) {
                r.it = it;
                return r;
            }
            if (!limok || !a.pivot(sl < 0 ? point(k) : Full{}, k, sl, out, f, p)) {
                if (!a.since || !a.invert())
                    break;
                reinv++;
                update = true;
                continue;
            }
            d.axpy(step, e);
            if (a.since >= nref || step > 1.e6 || step < -.00001) {
                if (!a.invert())
                    break;
                reinv++;
                update = true;
            }
        }
        r.it = it;
        r.err = max(0., -bad);
        if (a.mass[slot] < -max(1.0e-5, a.factor * pert * 1.1) ||
            (dep > 225 && a.mass[slot] < -2e-8))
            r.err = max(r.err, -a.mass[slot]);
        if (r.err > 1.e-8)
            simple_fail++;
        for (int j = 1; j <= N; j++) {
            r.z[j] = a.mean[j];
            r.z[j + N] = a.mean[j + N];
            r.mag[j] = a.mean[2 * N + j];
            if (j >= 3) {
                DF x = 2 * radius[j] * a.mean[3 * N + j] / tap[j] - sq(radius[j]);
                r.rm[j] = sqrt(max(0., x));
                if (constrained(j)) {
                    DF lo = lower[j] * 1.e-9, hi = upper[j] * 1.e-9;
                    r.mag[j] = max(r.mag[j], tap[j] * (x + lo * hi) / (lo + hi));
                }
            }
        }
        return r;
    }
    void show() {
        cerr << "n=" << nodes << " l=" << leaves << " conv=" << converged
             << " mis=" << simple_fail << " ref=" << reinv << " bad=" << pend
             << " maxd=" << maxd << " it=" << steps << " time=" << now() - start
             << " rad=" << rbranch << " dim=" << dyn / double(max(steps, 1LL)) << " path";
        for (int j : path)
            cerr << " " << j;
        cerr << "\n";
    }
    int choose(const Result &r, DF &gap) {

        DF sc = 0;
        int idx = -1;
        gap = 0;
        for (int j = 1; j <= N; j++) {
            if (j == 2)
                continue;
            DF dz = min(r.mag[j] * (1. - max(0., A[j].cd)),
                        r.mag[j] - sqrt(sq(r.z[j]) + sq(r.z[j + N])));
            if (dz < 1e-14 || A[j].d < 1e-7)
                continue;
            DF u = sqrt(sq(r.dual[j]) + sq(r.dual[j + N]));
            DF s = dz * pow(j, -expw) * pow(u + .0001, penal);
            if (s > sc)
                idx = j, sc = s;
            gap = max(gap, dz);
        }
        if (path.size() >= dmin) {
            for (int j = 3; j <= N; j++) {
                DF v = r.rm[j], low = r.mag[j], tt = tap[j];
                DF mag = hypot(r.z[j], r.z[j + N]);
                DF need = min(v * tt - mag, v * tt - low);
                double lo = lower[j] * 1.e-9, hi = upper[j] * 1.e-9;
                if (need <= 1e-12 || hi - lo < .0001 || v <= lo || v >= hi)
                    continue;
                DF u = hypot(r.dual[j], r.dual[j + N]);
                DF s = need * ratioW * pow(j, -expw) * pow(u + .0001, penal);
                if (s > sc)
                    idx = N + j, sc = s;
                gap = max(gap, need);
            }
        }
        if (idx < 0) {
            sc = 0;
            for (int j = 1; j <= N; j++) {
                if (j == 2 || A[j].d < 1e-6)
                    continue;
                DF h = 1. - A[j].cd, s = h * pow(j, -1.7);
                if (s > sc) {
                    sc = s;
                    idx = j;
                    gap = h;
                }
            }
        }
        return idx;
    }
    // Depth-first subdivision. Each child inherits the dual-feasible
    // parent basis since shrinking arcs or radii can only add faces.
    bool rec(State u, int dep) {
        ++nodes;
        maxd = max<long long>(maxd, dep);

        if (nodes > limit)
            return false;

        auto r = solve(u, passi, dep);
        if (r.margin > margin_tol) {
            leaf(r);
            return true;
        }
        DF gap = 0;
        int j = choose(r, gap);
        if (r.err > 1.e-8) {
            State v;
            v.active = make_shared<Basis>();
            if (u.active->mass[slot] < -1.e-7)
                v.active->factor = max(.005, u.active->factor * .05);
            auto h = solve(v, passi * 3, dep);
            if (h.margin > margin_tol) {
                leaf(h);
                return true;
            }
            if (h.err < r.err) {
                if (h.err <= 1e-8)
                    u = v;
                r = h;
                j = choose(r, gap);
            }
        }
        if (j < 0 || gap < 1e-12 || dep >= 345) {
            pend++;
            return false;
        }
        if (j > N) {
            ++rbranch;
            j -= N;
            int l = lower[j], h = upper[j];
            int x = llround(target[j] * 1.e9);
            int w = llround(focus * 1.e9);
            vector<int> pts = {l, h};
            if (l + 3 * w / 2 < x && x + 3 * w / 2 < h)
                pts = {l, x - w, x + w, h};
            else {
                int o = clamp(int(r.rm[j] * 1.e9), l + (h - l) / 8, h - (h - l) / 8);
                if (h - l > 4 * w)
                    pts = {l, max(l + 1, o - w), min(h - 1, o + w), h};
                else
                    pts = {l, l + (h - l) / 2, h};
            }
            cout << "R " << j;
            for (auto u : pts)
                cout << " " << u;
            cout << "\n";
            for (unsigned i = 1; i < pts.size(); i++) {
                lower[j] = pts[i - 1];
                upper[j] = pts[i];
                path.push_back(-j);
                if (!rec(u, dep + 1))
                    return false;
                path.pop_back();
            }
            lower[j] = l;
            upper[j] = h;
            return true;
        }
        Arc save = A[j];
        DF a = save.a, d = save.d;
        DF ph = atan2(r.z[j + N], r.z[j]),
           span = acos(min(1., hypot(r.z[j], r.z[j + N]) / max(1.e-15, r.mag[j])));
        auto old = sector[j];
        LL lo = old.l, hi = old.h;
        vector<LL> pts;
        DF trg = pc[j], rel = remainder(trg - a, 2 * pi);
        DF width = max(.001, wref * pow(j, shape));
        if (hi - lo == turn) {
            DF w = clamp(spl * span, .04, 1.45);
            if (wref > 0) {
                if (wobble >= 0)
                    w = min(max(width, w * wobble), w);
                ph = trg;
            }
            lo = (llround((ph - w) * turn / (2 * pi)) % turn + turn) % turn;
            hi = lo + turn;
            pts = {lo, lo + llround(w * turn / pi), hi};
        } else if (wref > 0 && abs(rel) < d * .90 && d > .4 * width) {
            DF w = min(.85 * (d - abs(rel)),
                       min(.58 * d, max(width, min(.38 * d, abs(wobble) * span))));
            pts = {lo, lo + llround((d + rel - w) * turn / (2 * pi)),
                   lo + llround((d + rel + w) * turn / (2 * pi)), hi};
        } else if (d > 1.3) {
            DF w = clamp(.83 * span, .07, .87);
            DF o = clamp(remainder(ph - a, 2 * pi), -d + w, d - w);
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
            path.push_back(j);
            if (!rec(u, dep + 1))
                return false;
            path.pop_back();
        }
        sector[j] = old;
        A[j] = save;
        return true;
    }
    bool run() {
        cout << "B " << N << " " << M << " " << anchor << " " << llround(c * 1000000000)
             << " " << llround(t0 * 1000000) << " " << llround(t1 * 1000000) << "\n";
        init();
        ifstream in(mesh);
        cout << in.rdbuf();
        State u;
        bool ok = rec(u, 0);
        if (ok)
            cout << "E\n";
        cerr << "min*1e12=" << weakest << " ";
        cerr << (ok ? "OK " : "NO ") << "c=" << setprecision(9) << c << " t=" << t0 << "-"
             << t1 << " ";
        show();
        return ok;
    }
};
int main(int argc, char **argv) {
    if (argc != 8)
        return 2;
    static Solver s;
    s.c = stod(argv[1]);
    s.t0 = stod(argv[2]);
    s.t1 = stod(argv[3]);
    s.wmin = stod(argv[4]);
    s.wmax = stod(argv[5]);
    int variant = stoi(argv[6]);
    s.mesh = argv[7];
    s.wref = .011;
    s.wobble = .4;
    if (s.wmin >= .050) {
        s.expw = 2.15;
        s.wref = .014;
        s.wobble = .46;
    } else if (s.wmin >= .024 && s.wmin < .039 && s.t0 == .677) {
        s.expw = 2.05;
        s.wref = .0155;
        s.wobble = .46;
    } else if (s.wmin >= .024 && s.wmin < .039 && s.t0 == .6796) {
        s.expw = 2.28;
        s.wref = .014;
        s.wobble = .45;
    }
    if (variant == 1) {
        s.expw = 2.38;
        s.wref = .012;
        s.wobble = .417;
        s.pert = 2.75e-5;
        s.ratioW = .085;
    }
    if (variant == 2) {
        s.expw = 2.22;
        s.wref = .014;
        s.wobble = .452;
        s.pert = 2.e-5;
        s.ratioW = .051;
    }
    ios::sync_with_stdio(false);
    cerr.tie(nullptr);
    return !s.run();
}
