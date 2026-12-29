// A separate, exact finite-field check of the hypothesis of of_distinct_ratios.
// Usage: g++ -std=c++17 -O3 ratios.cpp -o ratios && ./ratios 2 1500
// One row per successful size. No row is evidence about any other size.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
__extension__ using Wide = unsigned __int128;
using Vec = std::vector<U>;
using Pair = std::array<Vec, 2>;

// Field representatives are below p < 2^62. The intermediate product fits in 128 bits.
static U p;
static U add(U x, U y) { return x + y < p ? x + y : x + y - p; }
static U sub(U x, U y) { return x >= y ? x - y : p - (y - x); }
static U mul(U x, U y) { return U(Wide(x) * y % p); }

static U power(U x, U n) {
    U z = 1;
    for (; n; n >>= 1, x = mul(x, x))
        if (n & 1) z = mul(z, x);
    return z;
}

static U inverse(U x) {
    U y = power(x, p - 2);
    if (mul(x, y) != 1) throw std::logic_error("noninvertible denominator");
    return y;
}

// At every prime divisor q of p the witness has order divisible by 2^31.
// Thus q > sqrt(p), proving p prime. A zero return simply skips this candidate.
static U witness() {
    if (!(p & 1) || p >= (U(1) << 62) || (p - 1) % (U(1) << 31))
        throw std::logic_error("invalid modulus");
    for (U a = 2; a < 20; ++a)
        if (power(a, (p - 1) / 2) == p - 1) return a;
    return 0;
}

static U root_of_order(int order) {
    for (U a = 2; a < 100; ++a) {
        U z = power(a, (p - 1) / order);
        U v = 1;
        for (int j = 1; j <= order; ++j) {
            v = mul(v, z);
            if (v == 1) {
                if (j == order) return z;
                break;
            }
        }
    }
    return 0;
}

// Horizontal path eigenvectors form a basis because the n eigenvalues are distinct.
// In each mode the vertical recurrence leaves just one bottom boundary equation.
// Verify that only the constant mode has a zero coefficient in that equation.
// The same recurrences propose the first row of each of the two potentials.
static bool first_rows(int n, U root, Pair& v, const std::array<int, 2>& sink) {
    Vec modes, u(n);
    U z = 1;
    for (int k = 0; k < n; ++k, z = mul(z, root)) {
        U t = sub(sub(2, z), inverse(z));
        if (std::find(modes.begin(), modes.end(), t) != modes.end()) return false;
        modes.push_back(t);
        u[0] = 1;
        u[1] = sub(1, t);
        for (int x = 1; x + 1 < n; ++x)
            u[x + 1] = sub(mul(sub(2, t), u[x]), u[x - 1]);
        U norm = 0;
        for (int x = 0; x < n; ++x) {
            U lap = add(sub(u[x], u[std::max(x - 1, 0)]),
                        sub(u[x], u[std::min(x + 1, n - 1)]));
            if (lap != mul(t, u[x])) throw std::logic_error("invalid eigenvector");
            norm = add(norm, mul(u[x], u[x]));
        }
        if (!norm) return false;
        U prev = 1, cur = 1;
        for (int y = 0; y < n; ++y) {
            U next = sub(mul(add(2, t), cur), prev);
            prev = cur;
            cur = next;
        }
        U residual = sub(cur, prev);
        if ((residual == 0) != (k == 0)) return false;
        if (k == 0) continue;  // Fix the arbitrary additive constant.
        U weight = inverse(mul(residual, norm));
        for (int a = 0; a < 2; ++a) {
            U left = 0, right = 0;
            for (int y = 0; y < n; ++y) {
                U next = sub(mul(add(2, t), right), left);
                if (y == 0) next = sub(next, u[0]);
                if (y == sink[a] / n) next = add(next, u[sink[a] % n]);
                left = right;
                right = next;
            }
            U coef = mul(sub(left, right), weight);
            for (int x = 0; x < n; ++x) v[a][x] = add(v[a][x], mul(coef, u[x]));
        }
    }
    return true;
}

static void solve_and_check(int n, int sink, Vec& v) {
    for (int i = 0; i < n * n; ++i) {
        U delta = 0;
        if (i % n) delta = add(delta, sub(v[i], v[i - 1]));
        if (i % n != n - 1) delta = add(delta, sub(v[i], v[i + 1]));
        if (i >= n) delta = add(delta, sub(v[i], v[i - n]));
        if (i == 0) delta = sub(delta, 1);
        if (i == sink) delta = add(delta, 1);
        if (i + n < n * n) v[i + n] = add(v[i], delta);
        else if (delta) throw std::logic_error("bottom boundary failure");
    }
    // Audit the original Kirchhoff equation at every vertex, including corners.
    for (int i = 0; i < n * n; ++i) {
        U current = 0;
        for (int j : {i - 1, i + 1, i - n, i + n})
            if (0 <= j && j < n * n && (i / n == j / n || i % n == j % n))
                current = add(current, sub(v[i], v[j]));
        if (current != sub(i == 0, i == sink)) throw std::logic_error("bad drive");
    }
}

// Compute 1/J = ((a^2 + b^2)/(ab))^2. A single inversion and a backward
// sweep give all reciprocals. Equality over Q would survive reduction modulo p.
static bool distinct(int n, const Pair& v) {
    Vec keys, product, prefix;
    keys.reserve(n * n);
    product.reserve(n * n);
    prefix.reserve(n * n);
    U acc = 1;
    for (int y = 0; y < n; ++y) {
        for (int x = 1; x < n; ++x) {
            int j = y * n + x;
            U a = sub(v[0][j - 1], v[0][j]);
            U b = sub(v[1][j - 1], v[1][j]);
            if (2 * y == n - 1) {
                if (b) throw std::logic_error("middle-line symmetry failure");
                continue;
            }
            if (!a || !b) return false;
            keys.push_back(add(mul(a, a), mul(b, b)));
            product.push_back(mul(a, b));
            prefix.push_back(acc);
            acc = mul(acc, product.back());
        }
    }
    if (keys.size() != U((n - n % 2) * (n - 1))) throw std::logic_error("slot count");
    acc = inverse(acc);
    for (std::size_t j = keys.size(); j-- != 0;) {
        U ratio = mul(mul(acc, prefix[j]), keys[j]);
        keys[j] = mul(ratio, ratio);
        acc = mul(acc, product[j]);
    }
    if (acc != 1) throw std::logic_error("reciprocal sweep failure");
    std::sort(keys.begin(), keys.end());
    return std::adjacent_find(keys.begin(), keys.end()) == keys.end();
}

static bool verify(int n) {
    U step = (U(1) << 31) * n;
    // Bound the search. A modular tie can never establish a physical collision.
    p = ((U(1) << 61) / step + 1) * step + 1;
    for (int trial = 0; trial < 1024 && p < (U(1) << 62); ++trial, p += step) {
        U a = witness();
        if (!a) continue;
        U root = root_of_order(2 * n);
        if (!root) continue;
        Pair v{Vec(n * n), Vec(n * n)};
        std::array<int, 2> sink{n - 1, n * (n - 1)};  // B and C, source A.
        if (!first_rows(n, root, v, sink)) continue;
        for (int k = 0; k < 2; ++k) solve_and_check(n, sink[k], v[k]);
        if (!distinct(n, v)) continue;
        std::cout << n << ',' << p << ',' << a << ',' << root << ','
                  << (n - n % 2) * (n - 1) << '\n';
        return true;
    }
    return false;
}

int main(int argc, char** argv) try {
    if (argc != 3) throw std::invalid_argument("usage: ratios FIRST LAST");
    auto parse = [](const std::string& text) {
        std::size_t used = 0;
        int n = std::stoi(text, &used);
        if (used != text.size()) throw std::invalid_argument("expected an integer");
        return n;
    };
    int first = parse(argv[1]), last = parse(argv[2]);
    if (first < 2 || first > last || last > 5000)
        throw std::invalid_argument("require 2 <= FIRST <= LAST <= 5000");
    std::cout << "n,prime,witness,root,slots\n";
    for (int n = first; n <= last; ++n) {
        if (!verify(n)) throw std::runtime_error("inconclusive at n=" + std::to_string(n));
        if (n % 10 == 0) std::cout.flush();
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
