// superpoly_core.cpp — High-performance C++20 native combinatorial engine for superpoly.
//
// Implements N=1 and N=2 superpartition combinatorics, exact monomial and classical
// basis expansions, superspace polynomial expansions, and N=1 super-Schur Pieri rules
// (arXiv:1408.2807, arXiv:1511.05002, arXiv:1801.02421, arXiv:1903.07777).

#include <pybind11/pybind11.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace py = pybind11;

namespace {

__extension__ using i128 = __int128;

// ---------------------------------------------------------------------------
// Compact stack-buffered integer vector (zero heap allocation for len <= 24)
// ---------------------------------------------------------------------------
struct SmallIntVec {
    static constexpr std::size_t kInlineCap = 24;

    std::size_t len = 0;
    std::array<int, kInlineCap> inline_buf{};
    std::vector<int> heap_buf;

    SmallIntVec() = default;

    explicit SmallIntVec(std::size_t n, int val = 0) : len(n) {
        if (n <= kInlineCap) {
            std::fill_n(inline_buf.data(), n, val);
        } else {
            heap_buf.assign(n, val);
        }
    }

    int* data() noexcept { return len <= kInlineCap ? inline_buf.data() : heap_buf.data(); }
    const int* data() const noexcept { return len <= kInlineCap ? inline_buf.data() : heap_buf.data(); }

    int* begin() noexcept { return data(); }
    int* end() noexcept { return data() + len; }
    const int* begin() const noexcept { return data(); }
    const int* end() const noexcept { return data() + len; }

    std::size_t size() const noexcept { return len; }
    bool empty() const noexcept { return len == 0; }

    int& operator[](std::size_t i) noexcept { return data()[i]; }
    int operator[](std::size_t i) const noexcept { return data()[i]; }

    void clear() noexcept {
        len = 0;
        heap_buf.clear();
    }

    void push_back(int v) {
        if (len < kInlineCap) {
            inline_buf[len++] = v;
        } else if (len == kInlineCap) {
            heap_buf.reserve(kInlineCap * 2);
            heap_buf.assign(inline_buf.begin(), inline_buf.end());
            heap_buf.push_back(v);
            ++len;
        } else {
            heap_buf.push_back(v);
            ++len;
        }
    }

    void pop_back() noexcept {
        if (len == 0) return;
        if (len > kInlineCap) {
            heap_buf.pop_back();
            --len;
            if (len == kInlineCap) {
                std::copy(heap_buf.begin(), heap_buf.end(), inline_buf.begin());
                heap_buf.clear();
            }
        } else {
            --len;
        }
    }

    bool operator==(const SmallIntVec& o) const noexcept {
        if (len != o.len) return false;
        if (len == 0) return true;
        return std::memcmp(data(), o.data(), len * sizeof(int)) == 0;
    }

    std::size_t hash_value() const noexcept {
        std::uint64_t h = 14695981039346656037ULL ^ static_cast<std::uint64_t>(len);
        const int* p = data();
        for (std::size_t i = 0; i < len; ++i) {
            h ^= static_cast<std::uint64_t>(static_cast<std::uint32_t>(p[i])) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<std::size_t>(h);
    }
};

// ---------------------------------------------------------------------------
// Python C-API fast conversion helpers (RAII-safe, zero reference leaks)
// ---------------------------------------------------------------------------
SmallIntVec py_to_int_vec(py::handle obj, bool strip_zeros = false) {
    PyObject* fast = PySequence_Fast(obj.ptr(), "expected a sequence of integers");
    if (!fast) throw py::error_already_set();
    py::object guard = py::reinterpret_steal<py::object>(fast);

    const Py_ssize_t n = PySequence_Fast_GET_SIZE(fast);
    SmallIntVec out;
    for (Py_ssize_t i = 0; i < n; ++i) {
        PyObject* item = PySequence_Fast_GET_ITEM(fast, i);
        long v = PyLong_AsLong(item);
        if (v == -1 && PyErr_Occurred()) throw py::error_already_set();
        int iv = static_cast<int>(v);
        if (strip_zeros && iv == 0) continue;
        out.push_back(iv);
    }
    return out;
}

py::tuple int_vec_to_py_tuple(const SmallIntVec& v) {
    PyObject* tup = PyTuple_New(static_cast<Py_ssize_t>(v.size()));
    if (!tup) throw py::error_already_set();
    const int* d = v.data();
    for (std::size_t i = 0; i < v.size(); ++i) {
        PyObject* val = PyLong_FromLong(d[i]);
        if (!val) {
            Py_DECREF(tup);
            throw py::error_already_set();
        }
        PyTuple_SET_ITEM(tup, static_cast<Py_ssize_t>(i), val);
    }
    return py::reinterpret_steal<py::tuple>(tup);
}

py::tuple int_ptr_to_py_tuple(const int* d, std::size_t n) {
    PyObject* tup = PyTuple_New(static_cast<Py_ssize_t>(n));
    if (!tup) throw py::error_already_set();
    for (std::size_t i = 0; i < n; ++i) {
        PyObject* val = PyLong_FromLong(d[i]);
        if (!val) {
            Py_DECREF(tup);
            throw py::error_already_set();
        }
        PyTuple_SET_ITEM(tup, static_cast<Py_ssize_t>(i), val);
    }
    return py::reinterpret_steal<py::tuple>(tup);
}

py::object i128_to_py_int(i128 val) {
    constexpr i128 kMin64 = std::numeric_limits<std::int64_t>::min();
    constexpr i128 kMax64 = std::numeric_limits<std::int64_t>::max();
    if (val >= kMin64 && val <= kMax64) {
        PyObject* o = PyLong_FromLongLong(static_cast<long long>(val));
        if (!o) throw py::error_already_set();
        return py::reinterpret_steal<py::object>(o);
    }
    bool neg = val < 0;
    __extension__ unsigned __int128 u = neg ? static_cast<unsigned __int128>(-val)
                                            : static_cast<unsigned __int128>(val);
    std::uint64_t hi = static_cast<std::uint64_t>(u >> 64);
    std::uint64_t lo = static_cast<std::uint64_t>(u);
    py::object py_hi = py::reinterpret_steal<py::object>(PyLong_FromUnsignedLongLong(hi));
    py::object py_lo = py::reinterpret_steal<py::object>(PyLong_FromUnsignedLongLong(lo));
    py::object shift = py::reinterpret_steal<py::object>(PyLong_FromLong(64));
    py::object res = py::reinterpret_steal<py::object>(PyNumber_Lshift(py_hi.ptr(), shift.ptr()));
    res = py::reinterpret_steal<py::object>(PyNumber_Or(res.ptr(), py_lo.ptr()));
    if (neg) {
        res = py::reinterpret_steal<py::object>(PyNumber_Negative(res.ptr()));
    }
    return res;
}

// Fast exact factorial & multinomial in i128
i128 factorial_i128(int n) {
    static constexpr std::array<std::uint64_t, 21> kSmallFact = {
        1ULL,
        1ULL,
        2ULL,
        6ULL,
        24ULL,
        120ULL,
        720ULL,
        5040ULL,
        40320ULL,
        362880ULL,
        3628800ULL,
        39916800ULL,
        479001600ULL,
        6227020800ULL,
        87178291200ULL,
        1307674368000ULL,
        20922789888000ULL,
        355687428096000ULL,
        6402373705728000ULL,
        121645100408832000ULL,
        2432902008176640000ULL,
    };
    if (n <= 20) return static_cast<i128>(kSmallFact[static_cast<std::size_t>(n)]);
    i128 res = static_cast<i128>(kSmallFact[20]);
    for (int k = 21; k <= n; ++k) res *= k;
    return res;
}

// Exact multinomial coefficient (c_0 + ... + c_{k-1})! / (c_0! ... c_{k-1}!) without factorial overflow.
i128 multinomial_i128(const int* counts, std::size_t k) {
    if (k <= 1) return 1;
    int total = 0;
    for (std::size_t i = 0; i < k; ++i) total += counts[i];
    if (total <= 20) {
        i128 denom = 1;
        for (std::size_t i = 0; i < k; ++i) denom *= factorial_i128(counts[i]);
        return factorial_i128(total) / denom;
    }
    i128 res = 1;
    int running = counts[0];
    for (std::size_t i = 1; i < k; ++i) {
        int c = counts[i];
        int n = running + c;
        int r = std::min(c, running);
        i128 b = 1;
        for (int j = 1; j <= r; ++j) {
            b = (b * (n - r + j)) / j;
        }
        res *= b;
        running = n;
    }
    return res;
}

int inversion_count_arr(const int* a, std::size_t n) noexcept {
    int inv = 0;
    for (std::size_t i = 0; i + 1 < n; ++i) {
        int ai = a[i];
        for (std::size_t j = i + 1; j < n; ++j) {
            if (ai > a[j]) ++inv;
        }
    }
    return inv;
}

// Compare two sequences identically to Python tuple(-v for v in a) < tuple(-v for v in b)
bool neg_tuple_less(const SmallIntVec& a, const SmallIntVec& b) noexcept {
    const std::size_t m = std::min(a.size(), b.size());
    for (std::size_t i = 0; i < m; ++i) {
        if (a[i] != b[i]) return a[i] > b[i];
    }
    return a.size() < b.size();
}

// ---------------------------------------------------------------------------
// Ordinary partition utilities
// ---------------------------------------------------------------------------
enum class DomCmp : std::uint8_t { Eq = 0, Gt = 1, Lt = 2, Incomp = 3 };

DomCmp compare_partition_dom(const SmallIntVec& a, const SmallIntVec& b) noexcept {
    if (a == b) return DomCmp::Eq;
    int sum_a = 0, sum_b = 0;
    for (int x : a) sum_a += x;
    for (int x : b) sum_b += x;
    if (sum_a != sum_b) return DomCmp::Incomp;

    const std::size_t k = std::max(a.size(), b.size());
    int sa = 0, sb = 0;
    bool ge_all = true;
    bool le_all = true;
    for (std::size_t i = 0; i < k; ++i) {
        sa += (i < a.size()) ? a[i] : 0;
        sb += (i < b.size()) ? b[i] : 0;
        if (sa < sb) ge_all = false;
        if (sa > sb) le_all = false;
        if (!ge_all && !le_all) return DomCmp::Incomp;
    }
    if (ge_all) return DomCmp::Gt;
    if (le_all) return DomCmp::Lt;
    return DomCmp::Incomp;
}

SmallIntVec conjugate_partition(const SmallIntVec& part) {
    if (part.empty()) return {};
    int max_p = 0;
    for (int x : part) {
        if (x > max_p) max_p = x;
    }
    if (max_p <= 0) return {};
    SmallIntVec conj(static_cast<std::size_t>(max_p), 0);
    for (int x : part) {
        for (int j = 0; j < x; ++j) {
            conj[static_cast<std::size_t>(j)] += 1;
        }
    }
    return conj;
}

void gen_partitions_rec(int rem, int max_p, SmallIntVec& cur, std::vector<SmallIntVec>& out) {
    if (rem == 0) {
        out.push_back(cur);
        return;
    }
    int upper = std::min(rem, max_p);
    for (int v = upper; v >= 1; --v) {
        cur.push_back(v);
        gen_partitions_rec(rem - v, v, cur, out);
        cur.pop_back();
    }
}

std::vector<SmallIntVec> partitions_of(int n) {
    std::vector<SmallIntVec> out;
    if (n < 0) return out;
    SmallIntVec cur;
    gen_partitions_rec(n, n, cur, out);
    return out;
}

void gen_distinct_rec(int rem, int k, int upper, SmallIntVec& cur, std::vector<SmallIntVec>& out) {
    if (k == 0) {
        if (rem == 0) out.push_back(cur);
        return;
    }
    int low_sum = (k * (k - 1)) / 2;
    if (rem < low_sum) return;
    int max_v = std::min(upper, rem - ((k - 1) * (k - 2)) / 2);
    int min_v = k - 1;
    for (int v = max_v; v >= min_v; --v) {
        cur.push_back(v);
        gen_distinct_rec(rem - v, k - 1, v - 1, cur, out);
        cur.pop_back();
    }
}

std::vector<SmallIntVec> distinct_partitions_with_zeros(int n, int m) {
    std::vector<SmallIntVec> out;
    if (m < 0 || n < 0) return out;
    if (m == 0) {
        if (n == 0) out.emplace_back();
        return out;
    }
    if (n < (m * (m - 1)) / 2) return out;
    SmallIntVec cur;
    gen_distinct_rec(n, m, n, cur, out);
    return out;
}

void gen_weak_rec(int rem, int k, int upper, SmallIntVec& cur, std::vector<SmallIntVec>& out) {
    if (k == 0) {
        if (rem == 0) out.push_back(cur);
        return;
    }
    if (rem < k) return;
    int max_v = std::min(upper, rem - (k - 1));
    for (int v = max_v; v >= 1; --v) {
        cur.push_back(v - 1);
        gen_weak_rec(rem - v, k - 1, v, cur, out);
        cur.pop_back();
    }
}

std::vector<SmallIntVec> weak_partitions_with_zeros(int n, int length) {
    std::vector<SmallIntVec> out;
    if (length < 0 || n < 0) return out;
    if (length == 0) {
        if (n == 0) out.emplace_back();
        return out;
    }
    SmallIntVec cur;
    gen_weak_rec(n + length, length, n + 1, cur, out);
    return out;
}

// ===========================================================================
// PART 1: N=1 Superpartition Combinatorics
// ===========================================================================

struct N1Spart {
    SmallIntVec ferm;
    SmallIntVec bos;

    bool operator==(const N1Spart& o) const noexcept { return ferm == o.ferm && bos == o.bos; }
};

struct N1SpartHash {
    std::size_t operator()(const N1Spart& s) const noexcept {
        std::size_t h1 = s.ferm.hash_value();
        std::size_t h2 = s.bos.hash_value();
        return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
    }
};

py::tuple n1_to_py_tuple(const N1Spart& s) {
    PyObject* pair = PyTuple_New(2);
    if (!pair) throw py::error_already_set();
    py::tuple tf = int_vec_to_py_tuple(s.ferm);
    py::tuple tb = int_vec_to_py_tuple(s.bos);
    PyTuple_SET_ITEM(pair, 0, tf.release().ptr());
    PyTuple_SET_ITEM(pair, 1, tb.release().ptr());
    return py::reinterpret_steal<py::tuple>(pair);
}

SmallIntVec n1_star_impl(const SmallIntVec& ferm, const SmallIntVec& bos) {
    SmallIntVec parts;
    for (int x : ferm) {
        if (x > 0) parts.push_back(x);
    }
    for (int x : bos) {
        if (x > 0) parts.push_back(x);
    }
    std::sort(parts.begin(), parts.end(), std::greater<int>{});
    return parts;
}

SmallIntVec n1_circle_star_impl(const SmallIntVec& ferm, const SmallIntVec& bos) {
    SmallIntVec parts;
    for (int x : ferm) parts.push_back(x + 1);
    for (int x : bos) {
        if (x > 0) parts.push_back(x);
    }
    std::sort(parts.begin(), parts.end(), std::greater<int>{});
    return parts;
}

N1Spart n1_from_pair_impl(const SmallIntVec& s, const SmallIntVec& cs) {
    N1Spart res;
    for (std::size_t i = 0; i < cs.size(); ++i) {
        int a = cs[i];
        int b = (i < s.size()) ? s[i] : 0;
        int diff = a - b;
        if (diff == 0) {
            if (a > 0) res.bos.push_back(a);
        } else if (diff == 1) {
            res.ferm.push_back(b);
        } else {
            throw std::invalid_argument("Invalid partition pair: row difference not in {0, 1}");
        }
    }
    return res;
}

N1Spart n1_conjugate_impl(const SmallIntVec& ferm, const SmallIntVec& bos) {
    SmallIntVec s = n1_star_impl(ferm, bos);
    SmallIntVec cs = n1_circle_star_impl(ferm, bos);
    return n1_from_pair_impl(conjugate_partition(s), conjugate_partition(cs));
}

DomCmp n1_dom_cmp_impl(const SmallIntVec& a_ferm, const SmallIntVec& a_bos,
                       const SmallIntVec& b_ferm, const SmallIntVec& b_bos) {
    if (a_ferm == b_ferm && a_bos == b_bos) return DomCmp::Eq;
    if (a_ferm.size() != b_ferm.size()) return DomCmp::Incomp;
    int deg_a = 0, deg_b = 0;
    for (int x : a_ferm) deg_a += x;
    for (int x : a_bos) deg_a += x;
    for (int x : b_ferm) deg_b += x;
    for (int x : b_bos) deg_b += x;
    if (deg_a != deg_b) return DomCmp::Incomp;

    DomCmp c1 = compare_partition_dom(n1_star_impl(a_ferm, a_bos), n1_star_impl(b_ferm, b_bos));
    DomCmp c2 = compare_partition_dom(n1_circle_star_impl(a_ferm, a_bos), n1_circle_star_impl(b_ferm, b_bos));
    if ((c1 == DomCmp::Gt || c1 == DomCmp::Eq) && (c2 == DomCmp::Gt || c2 == DomCmp::Eq)) return DomCmp::Gt;
    if ((c1 == DomCmp::Lt || c1 == DomCmp::Eq) && (c2 == DomCmp::Lt || c2 == DomCmp::Eq)) return DomCmp::Lt;
    return DomCmp::Incomp;
}

const char* dom_cmp_to_str(DomCmp c) noexcept {
    switch (c) {
        case DomCmp::Eq: return "==";
        case DomCmp::Gt: return ">";
        case DomCmp::Lt: return "<";
        case DomCmp::Incomp: return "Non-comparable";
    }
    return "Non-comparable";
}

// 1-indexed circle coordinates (row, col) sorted by increasing row
std::vector<std::pair<int, int>> n1_circle_cells_impl(const SmallIntVec& star, const SmallIntVec& cstar) {
    std::vector<std::pair<int, int>> circles;
    circles.reserve(cstar.size());
    for (std::size_t i = 0; i < cstar.size(); ++i) {
        int s_len = (i < star.size()) ? star[i] : 0;
        if (cstar[i] > s_len) {
            circles.emplace_back(static_cast<int>(i + 1), cstar[i]);
        }
    }
    return circles;
}

std::vector<std::pair<int, int>> n1_fermionic_cells_impl(const SmallIntVec& ferm, const SmallIntVec& bos) {
    SmallIntVec s = n1_star_impl(ferm, bos);
    SmallIntVec cs = n1_circle_star_impl(ferm, bos);
    auto circles = n1_circle_cells_impl(s, cs);
    std::vector<std::pair<int, int>> coords;
    const std::size_t m = circles.size();
    coords.reserve((m * (m > 0 ? m - 1 : 0)) / 2);
    for (std::size_t a = 0; a < m; ++a) {
        for (std::size_t b = a + 1; b < m; ++b) {
            // circles[a].first < circles[b].first
            coords.emplace_back(circles[a].first, circles[b].second);
        }
    }
    std::sort(coords.begin(), coords.end());
    return coords;
}

std::vector<std::pair<int, int>> n1_bosonic_cells_impl(const SmallIntVec& ferm, const SmallIntVec& bos) {
    SmallIntVec s = n1_star_impl(ferm, bos);
    auto fcells = n1_fermionic_cells_impl(ferm, bos);
    // Both partition_cells(s) and fcells are sorted lexicographically!
    std::vector<std::pair<int, int>> bcells;
    std::size_t total = 0;
    for (int rlen : s) total += static_cast<std::size_t>(rlen);
    bcells.reserve(total >= fcells.size() ? total - fcells.size() : 0);

    std::size_t fi = 0;
    for (std::size_t i = 0; i < s.size(); ++i) {
        int row = static_cast<int>(i + 1);
        for (int col = 1; col <= s[i]; ++col) {
            std::pair<int, int> cell{row, col};
            if (fi < fcells.size() && fcells[fi] == cell) {
                ++fi;
            } else {
                bcells.push_back(cell);
            }
        }
    }
    return bcells;
}

int n1_zeta_impl(const SmallIntVec& ferm, const SmallIntVec& bos) {
    auto fcells = n1_fermionic_cells_impl(ferm, bos);
    if (fcells.empty()) return 0;
    auto bcells = n1_bosonic_cells_impl(ferm, bos);
    int total = 0;
    for (const auto& [bi, bj] : bcells) {
        for (const auto& [fi, fj] : fcells) {
            if (bj == fj && bi < fi) ++total;
        }
    }
    return total;
}

std::vector<N1Spart> n1_superpartitions_unsorted(int n, int m) {
    std::vector<N1Spart> res;
    if (n < 0 || m < 0) return res;
    int min_boxes = (m * (m - 1)) / 2;
    if (n < min_boxes) return res;
    if (m == 0) {
        for (auto& b : partitions_of(n)) {
            res.push_back(N1Spart{SmallIntVec{}, std::move(b)});
        }
    } else {
        for (int k = n; k >= min_boxes; --k) {
            auto f_list = distinct_partitions_with_zeros(k, m);
            auto b_list = partitions_of(n - k);
            for (const auto& f : f_list) {
                for (const auto& b : b_list) {
                    res.push_back(N1Spart{f, b});
                }
            }
        }
    }
    return res;
}

std::vector<N1Spart> n1_superpartitions_impl(int n, int m) {
    auto items = n1_superpartitions_unsorted(n, m);
    const std::size_t K = items.size();
    if (K <= 1) return items;

    std::vector<SmallIntVec> stars(K), cstars(K);
    for (std::size_t i = 0; i < K; ++i) {
        stars[i] = n1_star_impl(items[i].ferm, items[i].bos);
        cstars[i] = n1_circle_star_impl(items[i].ferm, items[i].bos);
    }

    // Count strictly dominating elements for each item (exact parity with sort_by_dominance)
    std::vector<int> dom_count(K, 0);
    for (std::size_t i = 0; i < K; ++i) {
        for (std::size_t j = i + 1; j < K; ++j) {
            DomCmp c1 = compare_partition_dom(stars[i], stars[j]);
            if (c1 == DomCmp::Incomp) continue;
            DomCmp c2 = compare_partition_dom(cstars[i], cstars[j]);
            if (c2 == DomCmp::Incomp) continue;
            if ((c1 == DomCmp::Gt || c1 == DomCmp::Eq) && (c2 == DomCmp::Gt || c2 == DomCmp::Eq)) {
                ++dom_count[j];
            } else if ((c1 == DomCmp::Lt || c1 == DomCmp::Eq) && (c2 == DomCmp::Lt || c2 == DomCmp::Eq)) {
                ++dom_count[i];
            }
        }
    }

    std::vector<std::size_t> order(K);
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](std::size_t i, std::size_t j) {
        if (dom_count[i] != dom_count[j]) return dom_count[i] < dom_count[j];
        if (!(cstars[i] == cstars[j])) return neg_tuple_less(cstars[i], cstars[j]);
        if (!(stars[i] == stars[j])) return neg_tuple_less(stars[i], stars[j]);
        return neg_tuple_less(items[i].ferm, items[j].ferm);
    });

    std::vector<N1Spart> sorted;
    sorted.reserve(K);
    for (std::size_t idx : order) sorted.push_back(std::move(items[idx]));
    return sorted;
}

// ===========================================================================
// PART 2: N=1 Hot Monomial & Classical Products
// ===========================================================================

using N1Map = std::unordered_map<N1Spart, i128, N1SpartHash>;

struct ValCount {
    int val;
    int count;
};

static void group_sorted_desc(const SmallIntVec& v, std::vector<ValCount>& out) {
    out.clear();
    for (int x : v) {
        if (!out.empty() && out.back().val == x) {
            out.back().count += 1;
        } else {
            out.push_back({x, 1});
        }
    }
}

// Exact N=1 monomial product m_left * m_right accumulated into `out` scaled by `scale`.
// Uses canonical multiset backtracking (every distinct pair-multiset visited exactly once).
void n1_monomial_product_into(const N1Spart& left, const N1Spart& right, i128 scale, N1Map& out) {
    if (scale == 0) return;
    if (left.ferm.empty() && left.bos.empty()) {
        out[right] += scale;
        return;
    }
    if (right.ferm.empty() && right.bos.empty()) {
        out[left] += scale;
        return;
    }

    const std::size_t ma = left.ferm.size();
    const std::size_t mb = right.ferm.size();
    const std::size_t m_tot = ma + mb;

    std::vector<ValCount> ga, gb;
    ga.reserve(left.bos.size());
    gb.reserve(right.bos.size());
    group_sorted_desc(left.bos, ga);
    group_sorted_desc(right.bos, gb);

    const std::size_t na = ga.size();
    const std::size_t nb = gb.size();

    // Maximum possible resulting fermionic part value
    int max_fval = 0;
    if (ma > 0) max_fval = std::max(max_fval, left.ferm[0] + (nb > 0 ? gb[0].val : 0));
    if (mb > 0) max_fval = std::max(max_fval, right.ferm[0] + (na > 0 ? ga[0].val : 0));

    std::vector<std::uint8_t> used_ferm(static_cast<std::size_t>(max_fval + 1), 0);
    struct FermChoice {
        int val;
        int tag;
    };
    std::vector<FermChoice> ferm_choices(m_tot);
    std::vector<FermChoice> ferm_sorted(m_tot);
    SmallIntVec cur_ferm;

    struct BosPair {
        int sum_val;
        int va_part;
        int count;
    };
    std::vector<BosPair> bos_pairs;
    bos_pairs.reserve(na * (nb + 1) + nb);
    std::vector<BosPair> bos_sorted;
    bos_sorted.reserve(na * (nb + 1) + nb);

    int cur_sign = 1;

    auto next_active_ia = [&](std::size_t start) -> std::size_t {
        while (start < na && ga[start].count == 0) ++start;
        return start;
    };

    // Stage 3: pair remaining bosonic groups of `left` with remaining bosonic groups of `right` + 0s
    auto rec_bos = [&](auto&& self, std::size_t ia, std::size_t ib, int rem_a) -> void {
        if (ia == na) {
            const std::size_t saved = bos_pairs.size();
            for (std::size_t t = 0; t < nb; ++t) {
                if (gb[t].count > 0) {
                    bos_pairs.push_back({gb[t].val, 0, gb[t].count});
                }
            }
            bos_sorted.assign(bos_pairs.begin(), bos_pairs.end());
            std::sort(bos_sorted.begin(), bos_sorted.end(), [](const BosPair& x, const BosPair& y) {
                return x.sum_val > y.sum_val;
            });

            SmallIntVec res_bos;
            i128 mult = 1;
            SmallIntVec grp_counts;
            std::size_t p = 0;
            while (p < bos_sorted.size()) {
                int sv = bos_sorted[p].sum_val;
                int g = 0;
                grp_counts.clear();
                while (p < bos_sorted.size() && bos_sorted[p].sum_val == sv) {
                    int c = bos_sorted[p].count;
                    g += c;
                    grp_counts.push_back(c);
                    ++p;
                }
                for (int r = 0; r < g; ++r) res_bos.push_back(sv);
                if (grp_counts.size() > 1) {
                    mult *= multinomial_i128(grp_counts.data(), grp_counts.size());
                }
            }
            out[N1Spart{cur_ferm, std::move(res_bos)}] += scale * cur_sign * mult;
            bos_pairs.resize(saved);
            return;
        }
        if (rem_a == 0) {
            std::size_t nia = next_active_ia(ia + 1);
            self(self, nia, 0, nia < na ? ga[nia].count : 0);
            return;
        }
        if (ib == nb) {
            bos_pairs.push_back({ga[ia].val, ga[ia].val, rem_a});
            std::size_t nia = next_active_ia(ia + 1);
            self(self, nia, 0, nia < na ? ga[nia].count : 0);
            bos_pairs.pop_back();
            return;
        }
        int max_k = std::min(rem_a, gb[ib].count);
        for (int k = 0; k <= max_k; ++k) {
            if (k > 0) {
                gb[ib].count -= k;
                bos_pairs.push_back({ga[ia].val + gb[ib].val, ga[ia].val, k});
            }
            self(self, ia, ib + 1, rem_a - k);
            if (k > 0) {
                bos_pairs.pop_back();
                gb[ib].count += k;
            }
        }
    };

    // Stage 2: pair fermionic parts of `right` with 0 or bosonic part of `left`
    auto rec_fb = [&](auto&& self, std::size_t idx_b) -> void {
        if (idx_b == mb) {
            ferm_sorted.assign(ferm_choices.begin(), ferm_choices.end());
            std::sort(ferm_sorted.begin(), ferm_sorted.end(), [](const FermChoice& x, const FermChoice& y) {
                return x.val > y.val;
            });
            cur_ferm.clear();
            int perm_arr[64];
            std::vector<int> perm_vec;
            int* perm_ptr = perm_arr;
            if (m_tot > 64) {
                perm_vec.resize(m_tot);
                perm_ptr = perm_vec.data();
            }
            for (std::size_t i = 0; i < m_tot; ++i) {
                cur_ferm.push_back(ferm_sorted[i].val);
                perm_ptr[i] = ferm_sorted[i].tag;
            }
            int inv = inversion_count_arr(perm_ptr, m_tot);
            cur_sign = (inv & 1) ? -1 : 1;

            std::size_t first_ia = next_active_ia(0);
            rec_bos(rec_bos, first_ia, 0, first_ia < na ? ga[first_ia].count : 0);
            return;
        }
        int fb_v = right.ferm[idx_b];
        int tag = static_cast<int>(ma + idx_b);
        // Option 0: pair with 0 from left
        if (!used_ferm[static_cast<std::size_t>(fb_v)]) {
            used_ferm[static_cast<std::size_t>(fb_v)] = 1;
            ferm_choices[ma + idx_b] = {fb_v, tag};
            self(self, idx_b + 1);
            used_ferm[static_cast<std::size_t>(fb_v)] = 0;
        }
        // Option t+1: pair with distinct bosonic part ga[t].val
        for (std::size_t t = 0; t < na; ++t) {
            if (ga[t].count == 0) continue;
            int fv = ga[t].val + fb_v;
            if (used_ferm[static_cast<std::size_t>(fv)]) continue;
            --ga[t].count;
            used_ferm[static_cast<std::size_t>(fv)] = 1;
            ferm_choices[ma + idx_b] = {fv, tag};
            self(self, idx_b + 1);
            used_ferm[static_cast<std::size_t>(fv)] = 0;
            ++ga[t].count;
        }
    };

    // Stage 1: pair fermionic parts of `left` with 0 or bosonic part of `right`
    auto rec_fa = [&](auto&& self, std::size_t idx_a) -> void {
        if (idx_a == ma) {
            rec_fb(rec_fb, 0);
            return;
        }
        int fa_v = left.ferm[idx_a];
        int tag = static_cast<int>(idx_a);
        // Option 0: pair with 0 from right
        if (!used_ferm[static_cast<std::size_t>(fa_v)]) {
            used_ferm[static_cast<std::size_t>(fa_v)] = 1;
            ferm_choices[idx_a] = {fa_v, tag};
            self(self, idx_a + 1);
            used_ferm[static_cast<std::size_t>(fa_v)] = 0;
        }
        // Option t+1: pair with distinct bosonic part gb[t].val
        for (std::size_t t = 0; t < nb; ++t) {
            if (gb[t].count == 0) continue;
            int fv = fa_v + gb[t].val;
            if (used_ferm[static_cast<std::size_t>(fv)]) continue;
            --gb[t].count;
            used_ferm[static_cast<std::size_t>(fv)] = 1;
            ferm_choices[idx_a] = {fv, tag};
            self(self, idx_a + 1);
            used_ferm[static_cast<std::size_t>(fv)] = 0;
            ++gb[t].count;
        }
    };

    rec_fa(rec_fa, 0);
}

// Fast specialized O(len) right-multiplication by singleton m_{(k;)} for p_to_m
void n1_mul_singleton_ferm(const N1Map& acc, int k, N1Map& out) {
    out.clear();
    out.reserve(acc.size() * 3);
    for (const auto& [sp, coeff] : acc) {
        if (coeff == 0) continue;
        // (a) pair k with 0 -> insert k into sp.ferm if absent
        auto insert_ferm = [&](int new_f, const SmallIntVec& new_bos) {
            SmallIntVec nf;
            bool inserted = false;
            int smaller_count = 0;
            for (int f : sp.ferm) {
                if (f == new_f) return;  // duplicate fermionic part -> vanishes
                if (!inserted && new_f > f) {
                    nf.push_back(new_f);
                    inserted = true;
                }
                if (f < new_f) ++smaller_count;
                nf.push_back(f);
            }
            if (!inserted) nf.push_back(new_f);
            int sgn = (smaller_count & 1) ? -1 : 1;
            out[N1Spart{std::move(nf), new_bos}] += coeff * sgn;
        };

        insert_ferm(k, sp.bos);

        // (b) pair k with each distinct bosonic part v in sp.bos
        for (std::size_t i = 0; i < sp.bos.size(); ++i) {
            int v = sp.bos[i];
            if (i > 0 && sp.bos[i - 1] == v) continue;  // distinct bosonic values only
            SmallIntVec nb;
            for (std::size_t j = 0; j < sp.bos.size(); ++j) {
                if (j != i) nb.push_back(sp.bos[j]);
            }
            insert_ferm(v + k, nb);
        }
    }
}

// Fast specialized O(len) right-multiplication by singleton m_{(; k)} (k > 0) for p_to_m
void n1_mul_singleton_bos(const N1Map& acc, int k, N1Map& out) {
    out.clear();
    out.reserve(acc.size() * 4);
    for (const auto& [sp, coeff] : acc) {
        if (coeff == 0) continue;

        auto insert_sorted_bos_and_count = [](const SmallIntVec& src, int skip_idx, int ins_val, SmallIntVec& dst) -> int {
            dst.clear();
            int existing = 0;
            bool inserted = false;
            for (std::size_t j = 0; j < src.size(); ++j) {
                if (static_cast<int>(j) == skip_idx) continue;
                int x = src[j];
                if (x == ins_val) ++existing;
                if (!inserted && ins_val >= x) {
                    dst.push_back(ins_val);
                    inserted = true;
                }
                dst.push_back(x);
            }
            if (!inserted) dst.push_back(ins_val);
            return existing + 1;
        };

        // (a) pair k with 0 -> insert k into sp.bos
        {
            SmallIntVec nb;
            int mult = insert_sorted_bos_and_count(sp.bos, -1, k, nb);
            out[N1Spart{sp.ferm, std::move(nb)}] += coeff * mult;
        }

        // (b) pair k with each distinct bosonic part v in sp.bos -> replace one v with v + k
        for (std::size_t i = 0; i < sp.bos.size(); ++i) {
            int v = sp.bos[i];
            if (i > 0 && sp.bos[i - 1] == v) continue;
            SmallIntVec nb;
            int mult = insert_sorted_bos_and_count(sp.bos, static_cast<int>(i), v + k, nb);
            out[N1Spart{sp.ferm, std::move(nb)}] += coeff * mult;
        }

        // (c) pair k with each fermionic part sp.ferm[i] -> replace with f + k
        for (std::size_t i = 0; i < sp.ferm.size(); ++i) {
            int f = sp.ferm[i];
            int nf_val = f + k;
            // Check duplicate and count elements strictly between f and nf_val
            bool dup = false;
            int passed = 0;
            for (std::size_t j = 0; j < sp.ferm.size(); ++j) {
                if (j == i) continue;
                int x = sp.ferm[j];
                if (x == nf_val) {
                    dup = true;
                    break;
                }
                if (x > f && x < nf_val) ++passed;
            }
            if (dup) continue;
            SmallIntVec nf;
            bool inserted = false;
            for (std::size_t j = 0; j < sp.ferm.size(); ++j) {
                if (j == i) continue;
                int x = sp.ferm[j];
                if (!inserted && nf_val > x) {
                    nf.push_back(nf_val);
                    inserted = true;
                }
                nf.push_back(x);
            }
            if (!inserted) nf.push_back(nf_val);
            int sgn = (passed & 1) ? -1 : 1;
            out[N1Spart{std::move(nf), sp.bos}] += coeff * sgn;
        }
    }
}

py::dict n1_map_to_py_dict(const N1Map& mp) {
    PyObject* d = PyDict_New();
    if (!d) throw py::error_already_set();
    py::dict guard = py::reinterpret_steal<py::dict>(d);
    for (const auto& [sp, coeff] : mp) {
        if (coeff == 0) continue;
        py::tuple key = n1_to_py_tuple(sp);
        py::object val = i128_to_py_int(coeff);
        if (PyDict_SetItem(d, key.ptr(), val.ptr()) < 0) throw py::error_already_set();
    }
    return guard;
}

N1Map n1_p_to_m_impl(const SmallIntVec& ferm, const SmallIntVec& bos) {
    N1Map acc, next;
    acc[N1Spart{}] = 1;
    for (int k : ferm) {
        n1_mul_singleton_ferm(acc, k, next);
        acc.swap(next);
    }
    for (int k : bos) {
        n1_mul_singleton_bos(acc, k, next);
        acc.swap(next);
    }
    return acc;
}

N1Map n1_e_to_m_impl(const SmallIntVec& ferm, const SmallIntVec& bos) {
    N1Map acc, next;
    acc[N1Spart{}] = 1;
    for (int k : ferm) {
        N1Spart factor;
        factor.ferm.push_back(0);
        for (int i = 0; i < k; ++i) factor.bos.push_back(1);
        next.clear();
        for (const auto& [sp, c] : acc) {
            if (c != 0) n1_monomial_product_into(sp, factor, c, next);
        }
        acc.swap(next);
    }
    for (int k : bos) {
        N1Spart factor;
        for (int i = 0; i < k; ++i) factor.bos.push_back(1);
        next.clear();
        for (const auto& [sp, c] : acc) {
            if (c != 0) n1_monomial_product_into(sp, factor, c, next);
        }
        acc.swap(next);
    }
    return acc;
}

N1Map n1_h_to_m_impl(const SmallIntVec& ferm, const SmallIntVec& bos) {
    N1Map acc, next;
    acc[N1Spart{}] = 1;
    for (int k : ferm) {
        auto h_terms = n1_superpartitions_unsorted(k, 1);
        next.clear();
        for (const auto& [sp, c] : acc) {
            if (c == 0) continue;
            for (const auto& ht : h_terms) {
                i128 w = static_cast<i128>(ht.ferm[0] + 1);
                n1_monomial_product_into(sp, ht, c * w, next);
            }
        }
        acc.swap(next);
    }
    for (int k : bos) {
        auto h_terms = n1_superpartitions_unsorted(k, 0);
        next.clear();
        for (const auto& [sp, c] : acc) {
            if (c == 0) continue;
            for (const auto& ht : h_terms) {
                n1_monomial_product_into(sp, ht, c, next);
            }
        }
        acc.swap(next);
    }
    return acc;
}

// Fast exact expansion of m_Lambda into {(theta_mask, x_exps): +/- 1}
py::dict n1_monomial_poly_terms_impl(const SmallIntVec& ferm, const SmallIntVec& bos, int n_vars) {
    if (n_vars < 0) throw std::invalid_argument("n_vars must be >= 0");
    if (n_vars > 64) throw std::invalid_argument("n_vars must be <= 64 for uint64_t theta_mask");
    const std::size_t N = static_cast<std::size_t>(n_vars);

    PyObject* d = PyDict_New();
    if (!d) throw py::error_already_set();
    py::dict guard = py::reinterpret_steal<py::dict>(d);

    const std::size_t total_len = ferm.size() + bos.size();
    if (total_len > N) return guard;

    // Encode each slot as (is_ferm, val): distinct entries are (1, ferm_i) and (0, bos_j) and (0, 0).
    struct Slot {
        std::uint8_t is_ferm;
        int val;
        bool operator<(const Slot& o) const noexcept {
            if (is_ferm != o.is_ferm) return is_ferm < o.is_ferm;
            return val < o.val;
        }
    };

    std::vector<Slot> comp;
    comp.reserve(N);
    for (int v : ferm) comp.push_back({1, v});
    for (int v : bos) comp.push_back({0, v});
    for (std::size_t i = total_len; i < N; ++i) comp.push_back({0, 0});
    std::sort(comp.begin(), comp.end());

    const std::size_t m = ferm.size();
    std::vector<int> fvals(m);
    std::vector<int> exps(N);

    py::object py_plus_one = py::reinterpret_steal<py::object>(PyLong_FromLong(1));
    py::object py_minus_one = py::reinterpret_steal<py::object>(PyLong_FromLong(-1));

    do {
        std::uint64_t mask = 0;
        std::size_t fi = 0;
        for (std::size_t idx = 0; idx < N; ++idx) {
            if (comp[idx].is_ferm) {
                mask |= (std::uint64_t{1} << idx);
                fvals[fi++] = comp[idx].val;
            }
            exps[idx] = comp[idx].val;
        }
        int asc = 0;
        for (std::size_t i = 0; i + 1 < m; ++i) {
            int vi = fvals[i];
            for (std::size_t j = i + 1; j < m; ++j) {
                if (vi < fvals[j]) ++asc;
            }
        }

        PyObject* key = PyTuple_New(2);
        if (!key) throw py::error_already_set();
        PyObject* py_mask = PyLong_FromUnsignedLongLong(mask);
        if (!py_mask) {
            Py_DECREF(key);
            throw py::error_already_set();
        }
        py::tuple py_exps = int_ptr_to_py_tuple(exps.data(), N);
        PyTuple_SET_ITEM(key, 0, py_mask);
        PyTuple_SET_ITEM(key, 1, py_exps.release().ptr());
        py::object key_guard = py::reinterpret_steal<py::object>(key);

        PyObject* coeff = (asc & 1) ? py_minus_one.ptr() : py_plus_one.ptr();
        if (PyDict_SetItem(d, key, coeff) < 0) throw py::error_already_set();
    } while (std::next_permutation(comp.begin(), comp.end()));

    return guard;
}

// ===========================================================================
// PART 3: N=1 Super-Schur Pieri Strip Predicates & Multiplication (RMI / RMII)
// ===========================================================================

// Returns 0 if Omega / Lambda is NOT an RMI horizontal strip; else +1 or -1 (exact Pieri sign).
// Reference: arXiv:1408.2807 Rule 4.1 & arXiv:1903.07777 Section "Pieri rules" (RMI).
int n1_is_horizontal_strip_I_impl(const SmallIntVec& om_ferm, const SmallIntVec& om_bos,
                                  const SmallIntVec& lam_ferm, const SmallIntVec& lam_bos,
                                  bool ferm) {
    const std::size_t expected_m = lam_ferm.size() + (ferm ? 1u : 0u);
    if (om_ferm.size() != expected_m) return 0;

    SmallIntVec os = n1_star_impl(om_ferm, om_bos);
    SmallIntVec ls = n1_star_impl(lam_ferm, lam_bos);

    // 1. Omega^* / Lambda^* must be a horizontal strip: os[i] >= ls[i] >= os[i+1]
    if (os.size() < ls.size()) return 0;
    for (std::size_t i = 0; i < os.size(); ++i) {
        int li = (i < ls.size()) ? ls[i] : 0;
        if (os[i] < li) return 0;
        if (i > 0) {
            int prev_l = (i - 1 < ls.size()) ? ls[i - 1] : 0;
            if (os[i] > prev_l) return 0;
        }
    }

    SmallIntVec ocs = n1_circle_star_impl(om_ferm, om_bos);
    SmallIntVec lcs = n1_circle_star_impl(lam_ferm, lam_bos);
    auto om_circles = n1_circle_cells_impl(os, ocs);
    auto lam_circles = n1_circle_cells_impl(ls, lcs);

    std::vector<std::uint8_t> om_used(om_circles.size(), 0);
    std::pair<int, int> rightmost_circ{-1, -1};

    if (ferm) {
        // Omega^(*) / Lambda^(*) must also be a horizontal strip, and its rightmost cell must be a circle of Omega.
        if (ocs.size() < lcs.size()) return 0;
        int best_col = -1;
        int best_row = -1;
        for (std::size_t i = 0; i < ocs.size(); ++i) {
            int lci = (i < lcs.size()) ? lcs[i] : 0;
            if (ocs[i] < lci) return 0;
            if (i > 0) {
                int prev_lc = (i - 1 < lcs.size()) ? lcs[i - 1] : 0;
                if (ocs[i] > prev_lc) return 0;  // column overlap in skew_cs
            }
            if (ocs[i] > lci) {
                // Rightmost cell in row i+1 of skew_cs is (i+1, ocs[i])
                if (ocs[i] > best_col) {
                    best_col = ocs[i];
                    best_row = static_cast<int>(i + 1);
                }
            }
        }
        if (best_col < 0) return 0;
        rightmost_circ = {best_row, best_col};
        bool found = false;
        for (std::size_t idx = 0; idx < om_circles.size(); ++idx) {
            if (om_circles[idx] == rightmost_circ) {
                om_used[idx] = 1;
                found = true;
                break;
            }
        }
        if (!found) return 0;
    }

    // Match each circle of Lambda (top-to-bottom) to an unused circle of Omega under RMI rules (i)-(iii)
    for (const auto& [r, c] : lam_circles) {
        // Stay in place?
        bool matched = false;
        for (std::size_t idx = 0; idx < om_circles.size(); ++idx) {
            if (!om_used[idx] && om_circles[idx].first == r && om_circles[idx].second == c) {
                om_used[idx] = 1;
                matched = true;
                break;
            }
        }
        if (matched) continue;

        // Rule (i) / (ii): moved horizontally right in the same row r
        for (std::size_t idx = 0; idx < om_circles.size(); ++idx) {
            if (!om_used[idx] && om_circles[idx].first == r) {
                int nc = om_circles[idx].second;
                if (nc < c) return 0;
                if (r == 1) {
                    om_used[idx] = 1;
                    matched = true;
                    break;
                }
                int prev_row_len = (static_cast<std::size_t>(r - 2) < ls.size()) ? ls[static_cast<std::size_t>(r - 2)] : 0;
                if (nc <= prev_row_len) {
                    om_used[idx] = 1;
                    matched = true;
                    break;
                }
                return 0;
            }
        }
        if (matched) continue;

        // Rule (iii): moved vertically down by 1 row in the same column
        for (std::size_t idx = 0; idx < om_circles.size(); ++idx) {
            if (!om_used[idx] && om_circles[idx].first == r + 1 && om_circles[idx].second == c) {
                om_used[idx] = 1;
                matched = true;
                break;
            }
        }
        if (!matched) return 0;
    }

    for (std::uint8_t u : om_used) {
        if (!u) return 0;
    }

    if (ferm) {
        int below = 0;
        for (const auto& oc : om_circles) {
            if (oc.first > rightmost_circ.first) ++below;
        }
        return (below & 1) ? -1 : 1;
    }
    return 1;
}

// Returns 0 if Omega / Lambda is NOT an RMII horizontal strip; else +1 or -1 (exact Pieri sign).
// Reference: arXiv:1903.07777 Section "Pieri rules" (RMII).
int n1_is_horizontal_strip_II_impl(const SmallIntVec& om_ferm, const SmallIntVec& om_bos,
                                   const SmallIntVec& lam_ferm, const SmallIntVec& lam_bos,
                                   bool ferm) {
    const std::size_t expected_m = lam_ferm.size() + (ferm ? 1u : 0u);
    if (om_ferm.size() != expected_m) return 0;

    SmallIntVec os = n1_star_impl(om_ferm, om_bos);
    SmallIntVec ls = n1_star_impl(lam_ferm, lam_bos);

    // 1. Omega^* / Lambda^* must be a horizontal strip
    if (os.size() < ls.size()) return 0;
    const int max_col = os.empty() ? 0 : os[0];
    std::vector<std::uint8_t> skew_row(os.size() + 2, 0);
    std::vector<std::uint8_t> skew_col(static_cast<std::size_t>(max_col + 2), 0);
    for (std::size_t i = 0; i < os.size(); ++i) {
        int li = (i < ls.size()) ? ls[i] : 0;
        if (os[i] < li) return 0;
        if (i > 0) {
            int prev_l = (i - 1 < ls.size()) ? ls[i - 1] : 0;
            if (os[i] > prev_l) return 0;
        }
        if (os[i] > li) {
            skew_row[i + 1] = 1;
            for (int col = li + 1; col <= os[i]; ++col) {
                skew_col[static_cast<std::size_t>(col)] = 1;
            }
        }
    }

    SmallIntVec ocs = n1_circle_star_impl(om_ferm, om_bos);
    SmallIntVec lcs = n1_circle_star_impl(lam_ferm, lam_bos);
    auto om_circles = n1_circle_cells_impl(os, ocs);
    auto lam_circles = n1_circle_cells_impl(ls, lcs);

    std::vector<std::uint8_t> om_used(om_circles.size(), 0);

    // Match circles from bottom to top
    for (std::size_t rev = lam_circles.size(); rev-- > 0;) {
        int r = lam_circles[rev].first;
        int c = lam_circles[rev].second;
        bool has_new_box = (static_cast<std::size_t>(r) < skew_row.size()) && (skew_row[static_cast<std::size_t>(r)] != 0);
        bool matched = false;
        if (!has_new_box) {
            for (std::size_t idx = 0; idx < om_circles.size(); ++idx) {
                if (!om_used[idx] && om_circles[idx].first == r && om_circles[idx].second == c) {
                    om_used[idx] = 1;
                    matched = true;
                    break;
                }
            }
        } else {
            for (std::size_t idx = 0; idx < om_circles.size(); ++idx) {
                if (!om_used[idx] && om_circles[idx].first == r + 1) {
                    om_used[idx] = 1;
                    matched = true;
                    break;
                }
            }
        }
        if (!matched) return 0;
    }

    if (ferm) {
        int added_idx = -1;
        for (std::size_t idx = 0; idx < om_circles.size(); ++idx) {
            if (!om_used[idx]) {
                if (added_idx != -1) return 0;
                added_idx = static_cast<int>(idx);
            }
        }
        if (added_idx == -1) return 0;
        const auto& [ar, ac] = om_circles[static_cast<std::size_t>(added_idx)];
        // No new box in column ac, and every column 1..ac-1 must have a new box
        if (static_cast<std::size_t>(ac) < skew_col.size() && skew_col[static_cast<std::size_t>(ac)]) return 0;
        for (int col = 1; col < ac; ++col) {
            if (static_cast<std::size_t>(col) >= skew_col.size() || !skew_col[static_cast<std::size_t>(col)]) return 0;
        }
        int below = 0;
        for (const auto& oc : om_circles) {
            if (oc.first > ar) ++below;
        }
        return (below & 1) ? -1 : 1;
    }

    for (std::uint8_t u : om_used) {
        if (!u) return 0;
    }
    return 1;
}

// Enumerate all superpartitions Omega with Omega^*/Lambda^* a horizontal r-strip and m_om circles,
// keeping those accepted by pred(om_ferm, om_bos, lam_ferm, lam_bos, ferm).
template <typename Pred>
N1Map n1_pieri_row_mult_impl(const SmallIntVec& lam_ferm, const SmallIntVec& lam_bos,
                             int r, bool ferm, Pred pred) {
    N1Map out;
    if (r < 0) return out;
    const std::size_t target_m = lam_ferm.size() + (ferm ? 1u : 0u);
    SmallIntVec ls = n1_star_impl(lam_ferm, lam_bos);
    const std::size_t L = ls.size();

    // Precompute suffix sums of max capacity for rows 1..L so we prune horizontal strips tightly
    std::vector<int> row_cap(L + 1, 0);
    row_cap[0] = r;  // row 0 unbounded up to r
    for (std::size_t i = 1; i <= L; ++i) {
        int cur_l = (i < L) ? ls[i] : 0;
        row_cap[i] = ls[i - 1] - cur_l;
    }
    std::vector<int> suf_cap(L + 2, 0);
    for (std::size_t i = L + 1; i-- > 0;) {
        suf_cap[i] = suf_cap[i + 1] + row_cap[i];
    }

    SmallIntVec os(L + 1, 0);

    // Given fixed Omega^* (with trailing 0s stripped), choose target_m distinct circle values
    // from {distinct positive values in Omega^*} U {0}.
    auto emit_for_os = [&](std::size_t os_len) {
        // Group distinct values in os[0..os_len-1] descending, plus optional 0
        std::vector<ValCount> groups;
        groups.reserve(os_len + 1);
        for (std::size_t i = 0; i < os_len; ++i) {
            int v = os[i];
            if (!groups.empty() && groups.back().val == v) {
                groups.back().count += 1;
            } else {
                groups.push_back({v, 1});
            }
        }
        groups.push_back({0, 1});  // optional 0-length fermionic row

        if (groups.size() < target_m) return;

        SmallIntVec om_ferm;
        std::vector<std::uint8_t> chosen(groups.size(), 0);

        auto choose_circles = [&](auto&& self, std::size_t gidx, std::size_t rem_m) -> void {
            if (rem_m == 0) {
                SmallIntVec om_bos;
                for (std::size_t i = 0; i + 1 < groups.size(); ++i) {
                    int cnt = groups[i].count - (chosen[i] ? 1 : 0);
                    for (int c = 0; c < cnt; ++c) om_bos.push_back(groups[i].val);
                }
                int coeff = pred(om_ferm, om_bos, lam_ferm, lam_bos, ferm);
                if (coeff != 0) {
                    out[N1Spart{om_ferm, std::move(om_bos)}] = coeff;
                }
                return;
            }
            if (groups.size() - gidx < rem_m) return;
            // Pick groups[gidx]
            chosen[gidx] = 1;
            om_ferm.push_back(groups[gidx].val);
            self(self, gidx + 1, rem_m - 1);
            om_ferm.pop_back();
            chosen[gidx] = 0;
            // Skip groups[gidx]
            self(self, gidx + 1, rem_m);
        };

        choose_circles(choose_circles, 0, target_m);
    };

    auto gen_strips = [&](auto&& self, std::size_t row, int rem) -> void {
        if (row == L + 1) {
            if (rem == 0) {
                std::size_t len = L + 1;
                while (len > 0 && os[len - 1] == 0) --len;
                emit_for_os(len);
            }
            return;
        }
        int base = (row < L) ? ls[row] : 0;
        int lo = std::max(0, rem - suf_cap[row + 1]);
        int hi = std::min(rem, row_cap[row]);
        for (int d = hi; d >= lo; --d) {
            os[row] = base + d;
            self(self, row + 1, rem - d);
        }
    };

    gen_strips(gen_strips, 0, r);
    return out;
}

// ===========================================================================
// PART 4: N=2 Hot Combinatorics
// ===========================================================================

struct N2Spart {
    SmallIntVec pt;
    SmallIntVec phi;
    SmallIntVec theta;
    SmallIntVec bos;

    bool operator==(const N2Spart& o) const noexcept {
        return pt == o.pt && phi == o.phi && theta == o.theta && bos == o.bos;
    }
};

struct N2SpartHash {
    std::size_t operator()(const N2Spart& s) const noexcept {
        std::size_t h = s.pt.hash_value();
        auto mix = [&](std::size_t x) { h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); };
        mix(s.phi.hash_value());
        mix(s.theta.hash_value());
        mix(s.bos.hash_value());
        return h;
    }
};

N2Spart py_to_n2_spart(py::handle obj) {
    PyObject* fast = PySequence_Fast(obj.ptr(), "expected a 4-tuple (phitheta, phi, theta, bosonic)");
    if (!fast) throw py::error_already_set();
    py::object guard = py::reinterpret_steal<py::object>(fast);
    if (PySequence_Fast_GET_SIZE(fast) != 4) {
        throw std::invalid_argument("N2 superpartition must be a 4-tuple (phitheta, phi, theta, bosonic)");
    }
    N2Spart res;
    res.pt = py_to_int_vec(PySequence_Fast_GET_ITEM(fast, 0), false);
    res.phi = py_to_int_vec(PySequence_Fast_GET_ITEM(fast, 1), false);
    res.theta = py_to_int_vec(PySequence_Fast_GET_ITEM(fast, 2), false);
    res.bos = py_to_int_vec(PySequence_Fast_GET_ITEM(fast, 3), true);
    return res;
}

py::tuple n2_to_py_tuple(const N2Spart& s) {
    PyObject* quad = PyTuple_New(4);
    if (!quad) throw py::error_already_set();
    py::tuple t0 = int_vec_to_py_tuple(s.pt);
    py::tuple t1 = int_vec_to_py_tuple(s.phi);
    py::tuple t2 = int_vec_to_py_tuple(s.theta);
    py::tuple t3 = int_vec_to_py_tuple(s.bos);
    PyTuple_SET_ITEM(quad, 0, t0.release().ptr());
    PyTuple_SET_ITEM(quad, 1, t1.release().ptr());
    PyTuple_SET_ITEM(quad, 2, t2.release().ptr());
    PyTuple_SET_ITEM(quad, 3, t3.release().ptr());
    return py::reinterpret_steal<py::tuple>(quad);
}

std::array<int, 3> py_to_mode(py::handle obj) {
    auto v = py_to_int_vec(obj, false);
    if (v.size() != 3) throw std::invalid_argument("mode must be a 3-tuple permutation of (1, 2, 3)");
    std::array<int, 3> m{v[0], v[1], v[2]};
    std::array<int, 3> sorted = m;
    std::sort(sorted.begin(), sorted.end());
    if (sorted != std::array<int, 3>{1, 2, 3}) {
        throw std::invalid_argument("mode must be a permutation of (1, 2, 3)");
    }
    return m;
}

SmallIntVec n2_lambda_circle(const N2Spart& s, bool act1, bool act2, bool act3) {
    SmallIntVec parts;
    for (int x : s.pt) {
        int v = act1 ? (x + 1) : x;
        if (v > 0) parts.push_back(v);
    }
    for (int x : s.phi) {
        int v = act2 ? (x + 1) : x;
        if (v > 0) parts.push_back(v);
    }
    for (int x : s.theta) {
        int v = act3 ? (x + 1) : x;
        if (v > 0) parts.push_back(v);
    }
    for (int x : s.bos) {
        if (x > 0) parts.push_back(x);
    }
    std::sort(parts.begin(), parts.end(), std::greater<int>{});
    return parts;
}

std::array<SmallIntVec, 4> n2_star_quatuor_impl(const N2Spart& s, const std::array<int, 3>& mode) {
    std::array<SmallIntVec, 4> q;
    bool a1 = false, a2 = false, a3 = false;
    q[0] = n2_lambda_circle(s, a1, a2, a3);
    for (std::size_t k = 0; k < 3; ++k) {
        if (mode[k] == 1) a1 = true;
        else if (mode[k] == 2) a2 = true;
        else if (mode[k] == 3) a3 = true;
        q[k + 1] = n2_lambda_circle(s, a1, a2, a3);
    }
    return q;
}

DomCmp n2_dom_cmp_quatuor(const std::array<SmallIntVec, 4>& q1,
                          const std::array<SmallIntVec, 4>& q2) noexcept {
    bool has_gt = false;
    bool has_lt = false;
    for (std::size_t k = 0; k < 4; ++k) {
        DomCmp c = compare_partition_dom(q1[k], q2[k]);
        if (c == DomCmp::Incomp) return DomCmp::Incomp;
        if (c == DomCmp::Gt) has_gt = true;
        else if (c == DomCmp::Lt) has_lt = true;
        if (has_gt && has_lt) return DomCmp::Incomp;
    }
    if (has_gt) return DomCmp::Gt;
    if (has_lt) return DomCmp::Lt;
    return DomCmp::Eq;
}

DomCmp n2_dom_cmp_impl(const N2Spart& a, const N2Spart& b, const std::array<int, 3>& mode) {
    if (a == b) return DomCmp::Eq;
    if (a.phi.size() != b.phi.size() || a.theta.size() != b.theta.size() || a.pt.size() != b.pt.size()) {
        return DomCmp::Incomp;
    }
    int deg_a = 0, deg_b = 0;
    for (int x : a.pt) deg_a += x;
    for (int x : a.phi) deg_a += x;
    for (int x : a.theta) deg_a += x;
    for (int x : a.bos) deg_a += x;
    for (int x : b.pt) deg_b += x;
    for (int x : b.phi) deg_b += x;
    for (int x : b.theta) deg_b += x;
    for (int x : b.bos) deg_b += x;
    if (deg_a != deg_b) return DomCmp::Incomp;
    return n2_dom_cmp_quatuor(n2_star_quatuor_impl(a, mode), n2_star_quatuor_impl(b, mode));
}

std::vector<N2Spart> n2_superpartitions_impl(int n, int mbar, int mubar, int mbarbar,
                                             const std::array<int, 3>& mode) {
    std::vector<N2Spart> items;
    if (mbar < 0 || mubar < 0 || mbarbar < 0) return items;
    int min_phi = (mbar * (mbar - 1)) / 2;
    int min_theta = (mubar * (mubar - 1)) / 2;
    if (n < min_phi + min_theta) return items;

    for (int deg_pt = n - min_phi - min_theta; deg_pt >= 0; --deg_pt) {
        auto pts_list = weak_partitions_with_zeros(deg_pt, mbarbar);
        for (int deg_phi = n - deg_pt - min_theta; deg_phi >= min_phi; --deg_phi) {
            auto phi_list = distinct_partitions_with_zeros(deg_phi, mbar);
            for (int deg_theta = n - deg_pt - deg_phi; deg_theta >= min_theta; --deg_theta) {
                int deg_z = n - deg_pt - deg_phi - deg_theta;
                auto theta_list = distinct_partitions_with_zeros(deg_theta, mubar);
                auto z_list = partitions_of(deg_z);
                for (const auto& pt : pts_list) {
                    for (const auto& ph : phi_list) {
                        for (const auto& th : theta_list) {
                            for (const auto& bo : z_list) {
                                items.push_back(N2Spart{pt, ph, th, bo});
                            }
                        }
                    }
                }
            }
        }
    }

    const std::size_t K = items.size();
    if (K <= 1) return items;

    std::vector<std::array<SmallIntVec, 4>> quats(K);
    for (std::size_t i = 0; i < K; ++i) {
        quats[i] = n2_star_quatuor_impl(items[i], mode);
    }

    std::vector<int> dom_count(K, 0);
    for (std::size_t i = 0; i < K; ++i) {
        for (std::size_t j = i + 1; j < K; ++j) {
            DomCmp c = n2_dom_cmp_quatuor(quats[i], quats[j]);
            if (c == DomCmp::Gt) ++dom_count[j];
            else if (c == DomCmp::Lt) ++dom_count[i];
        }
    }

    std::vector<std::size_t> order(K);
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](std::size_t i, std::size_t j) {
        if (dom_count[i] != dom_count[j]) return dom_count[i] < dom_count[j];
        for (std::size_t k = 0; k < 4; ++k) {
            if (!(quats[i][k] == quats[j][k])) return neg_tuple_less(quats[i][k], quats[j][k]);
        }
        return false;
    });

    std::vector<N2Spart> sorted;
    sorted.reserve(K);
    for (std::size_t idx : order) sorted.push_back(std::move(items[idx]));
    return sorted;
}

using N2Map = std::unordered_map<N2Spart, i128, N2SpartHash>;

// Exact sector-preserving N=2 monomial product m_left * m_right accumulated into `out` scaled by `scale`.
// 5-stage canonical multiset backtracking (every distinct pair-multiset visited exactly once).
void n2_monomial_product_into(const N2Spart& left, const N2Spart& right, i128 scale, N2Map& out) {
    if (scale == 0) return;
    if (left.pt.empty() && left.phi.empty() && left.theta.empty() && left.bos.empty()) {
        out[right] += scale;
        return;
    }
    if (right.pt.empty() && right.phi.empty() && right.theta.empty() && right.bos.empty()) {
        out[left] += scale;
        return;
    }

    // Build canonical sorted fermionic lists (T and C interleaved by (val, T > C) descending)
    // kind_rank: 2 = T (phi), 1 = C (theta)
    struct FermRow {
        int val;
        std::uint8_t kind;  // 2 = T, 1 = C
        int tag;
    };

    std::vector<FermRow> fa_rows, fb_rows;
    fa_rows.reserve(left.phi.size() + left.theta.size());
    for (int v : left.phi) fa_rows.push_back({v, 2, 0});
    for (int v : left.theta) fa_rows.push_back({v, 1, 0});
    std::sort(fa_rows.begin(), fa_rows.end(), [](const FermRow& x, const FermRow& y) {
        if (x.val != y.val) return x.val > y.val;
        return x.kind > y.kind;
    });
    for (std::size_t i = 0; i < fa_rows.size(); ++i) fa_rows[i].tag = static_cast<int>(i);

    fb_rows.reserve(right.phi.size() + right.theta.size());
    for (int v : right.phi) fb_rows.push_back({v, 2, 0});
    for (int v : right.theta) fb_rows.push_back({v, 1, 0});
    std::sort(fb_rows.begin(), fb_rows.end(), [](const FermRow& x, const FermRow& y) {
        if (x.val != y.val) return x.val > y.val;
        return x.kind > y.kind;
    });
    const std::size_t nfa = fa_rows.size();
    const std::size_t nfb = fb_rows.size();
    const std::size_t nf_tot = nfa + nfb;
    for (std::size_t i = 0; i < nfb; ++i) fb_rows[i].tag = static_cast<int>(nfa + i);

    std::vector<ValCount> pta, ptb, ba, bb;
    group_sorted_desc(left.pt, pta);
    group_sorted_desc(right.pt, ptb);
    group_sorted_desc(left.bos, ba);
    group_sorted_desc(right.bos, bb);

    const std::size_t npta = pta.size();
    const std::size_t nptb = ptb.size();
    const std::size_t nba = ba.size();
    const std::size_t nbb = bb.size();

    int max_fval = 0;
    if (nfa > 0) max_fval = std::max(max_fval, fa_rows[0].val + (nbb > 0 ? bb[0].val : 0));
    if (nfb > 0) max_fval = std::max(max_fval, fb_rows[0].val + (nba > 0 ? ba[0].val : 0));

    std::vector<std::uint8_t> used_T(static_cast<std::size_t>(max_fval + 1), 0);
    std::vector<std::uint8_t> used_C(static_cast<std::size_t>(max_fval + 1), 0);

    std::vector<FermRow> ferm_choices(nf_tot);
    std::vector<FermRow> ferm_sorted(nf_tot);
    SmallIntVec cur_phi, cur_theta, cur_pt;
    int cur_sign = 1;
    i128 cur_mult_tc = 1;

    struct TcPair {
        int sum_val;
        std::uint8_t from_left_tc;
        int orig_val;
        int count;
    };
    std::vector<TcPair> tc_pairs;
    tc_pairs.reserve(npta * (nbb + 1) + nptb * (nba + 1));
    std::vector<TcPair> tc_sorted;
    tc_sorted.reserve(npta * (nbb + 1) + nptb * (nba + 1));

    struct BosPair {
        int sum_val;
        int va_part;
        int count;
    };
    std::vector<BosPair> bos_pairs;
    bos_pairs.reserve(nba * (nbb + 1) + nbb);
    std::vector<BosPair> bos_sorted;
    bos_sorted.reserve(nba * (nbb + 1) + nbb);

    auto next_active_ba = [&](std::size_t start) -> std::size_t {
        while (start < nba && ba[start].count == 0) ++start;
        return start;
    };

    // Stage 5: remaining bosonic parts of left vs remaining bosonic parts of right + 0s
    auto rec_bos = [&](auto&& self, std::size_t ia, std::size_t ib, int rem_a) -> void {
        if (ia == nba) {
            const std::size_t saved = bos_pairs.size();
            for (std::size_t t = 0; t < nbb; ++t) {
                if (bb[t].count > 0) bos_pairs.push_back({bb[t].val, 0, bb[t].count});
            }
            bos_sorted.assign(bos_pairs.begin(), bos_pairs.end());
            std::sort(bos_sorted.begin(), bos_sorted.end(), [](const BosPair& x, const BosPair& y) {
                return x.sum_val > y.sum_val;
            });

            SmallIntVec res_bos;
            i128 mult_bos = 1;
            SmallIntVec grp_counts;
            std::size_t p = 0;
            while (p < bos_sorted.size()) {
                int sv = bos_sorted[p].sum_val;
                int g = 0;
                grp_counts.clear();
                while (p < bos_sorted.size() && bos_sorted[p].sum_val == sv) {
                    int c = bos_sorted[p].count;
                    g += c;
                    grp_counts.push_back(c);
                    ++p;
                }
                for (int r = 0; r < g; ++r) res_bos.push_back(sv);
                if (grp_counts.size() > 1) {
                    mult_bos *= multinomial_i128(grp_counts.data(), grp_counts.size());
                }
            }

            out[N2Spart{cur_pt, cur_phi, cur_theta, std::move(res_bos)}] +=
                scale * cur_sign * cur_mult_tc * mult_bos;
            bos_pairs.resize(saved);
            return;
        }
        if (rem_a == 0) {
            std::size_t nia = next_active_ba(ia + 1);
            self(self, nia, 0, nia < nba ? ba[nia].count : 0);
            return;
        }
        if (ib == nbb) {
            bos_pairs.push_back({ba[ia].val, ba[ia].val, rem_a});
            std::size_t nia = next_active_ba(ia + 1);
            self(self, nia, 0, nia < nba ? ba[nia].count : 0);
            bos_pairs.pop_back();
            return;
        }
        int max_k = std::min(rem_a, bb[ib].count);
        for (int k = 0; k <= max_k; ++k) {
            if (k > 0) {
                bb[ib].count -= k;
                bos_pairs.push_back({ba[ia].val + bb[ib].val, ba[ia].val, k});
            }
            self(self, ia, ib + 1, rem_a - k);
            if (k > 0) {
                bos_pairs.pop_back();
                bb[ib].count += k;
            }
        }
    };

    // Stage 4: pair right.pt groups with remaining left.bos + 0s
    auto rec_ptb = [&](auto&& self, std::size_t ipt, std::size_t iba, int rem_pt) -> void {
        if (ipt == nptb) {
            tc_sorted.assign(tc_pairs.begin(), tc_pairs.end());
            std::sort(tc_sorted.begin(), tc_sorted.end(), [](const TcPair& x, const TcPair& y) {
                return x.sum_val > y.sum_val;
            });
            cur_pt.clear();
            i128 mult_tc = 1;
            SmallIntVec grp_counts;
            std::size_t p = 0;
            while (p < tc_sorted.size()) {
                int sv = tc_sorted[p].sum_val;
                int g = 0;
                grp_counts.clear();
                while (p < tc_sorted.size() && tc_sorted[p].sum_val == sv) {
                    int c = tc_sorted[p].count;
                    g += c;
                    grp_counts.push_back(c);
                    ++p;
                }
                for (int r = 0; r < g; ++r) cur_pt.push_back(sv);
                if (grp_counts.size() > 1) {
                    mult_tc *= multinomial_i128(grp_counts.data(), grp_counts.size());
                }
            }
            cur_mult_tc = mult_tc;
            std::size_t first_ia = next_active_ba(0);
            rec_bos(rec_bos, first_ia, 0, first_ia < nba ? ba[first_ia].count : 0);
            return;
        }
        if (rem_pt == 0) {
            std::size_t ni = ipt + 1;
            self(self, ni, 0, ni < nptb ? ptb[ni].count : 0);
            return;
        }
        if (iba == nba) {
            tc_pairs.push_back({ptb[ipt].val, 0, ptb[ipt].val, rem_pt});
            std::size_t ni = ipt + 1;
            self(self, ni, 0, ni < nptb ? ptb[ni].count : 0);
            tc_pairs.pop_back();
            return;
        }
        int max_k = std::min(rem_pt, ba[iba].count);
        for (int k = 0; k <= max_k; ++k) {
            if (k > 0) {
                ba[iba].count -= k;
                tc_pairs.push_back({ba[iba].val + ptb[ipt].val, 0, ptb[ipt].val, k});
            }
            self(self, ipt, iba + 1, rem_pt - k);
            if (k > 0) {
                tc_pairs.pop_back();
                ba[iba].count += k;
            }
        }
    };

    // Stage 3: pair left.pt groups with remaining right.bos + 0s
    auto rec_pta = [&](auto&& self, std::size_t ipt, std::size_t ibb, int rem_pt) -> void {
        if (ipt == npta) {
            rec_ptb(rec_ptb, 0, 0, nptb > 0 ? ptb[0].count : 0);
            return;
        }
        if (rem_pt == 0) {
            std::size_t ni = ipt + 1;
            self(self, ni, 0, ni < npta ? pta[ni].count : 0);
            return;
        }
        if (ibb == nbb) {
            tc_pairs.push_back({pta[ipt].val, 1, pta[ipt].val, rem_pt});
            std::size_t ni = ipt + 1;
            self(self, ni, 0, ni < npta ? pta[ni].count : 0);
            tc_pairs.pop_back();
            return;
        }
        int max_k = std::min(rem_pt, bb[ibb].count);
        for (int k = 0; k <= max_k; ++k) {
            if (k > 0) {
                bb[ibb].count -= k;
                tc_pairs.push_back({pta[ipt].val + bb[ibb].val, 1, pta[ipt].val, k});
            }
            self(self, ipt, ibb + 1, rem_pt - k);
            if (k > 0) {
                tc_pairs.pop_back();
                bb[ibb].count += k;
            }
        }
    };

    // Stage 2: pair fermionic (T/C) rows of right with 0 or bosonic part of left
    auto rec_fb = [&](auto&& self, std::size_t idx_b) -> void {
        if (idx_b == nfb) {
            ferm_sorted.assign(ferm_choices.begin(), ferm_choices.end());
            std::sort(ferm_sorted.begin(), ferm_sorted.end(), [](const FermRow& x, const FermRow& y) {
                if (x.val != y.val) return x.val > y.val;
                return x.kind > y.kind;
            });
            cur_phi.clear();
            cur_theta.clear();
            int perm_arr[64];
            std::vector<int> perm_vec;
            int* perm_ptr = perm_arr;
            if (nf_tot > 64) {
                perm_vec.resize(nf_tot);
                perm_ptr = perm_vec.data();
            }
            for (std::size_t i = 0; i < nf_tot; ++i) {
                if (ferm_sorted[i].kind == 2) cur_phi.push_back(ferm_sorted[i].val);
                else cur_theta.push_back(ferm_sorted[i].val);
                perm_ptr[i] = ferm_sorted[i].tag;
            }
            int inv = inversion_count_arr(perm_ptr, nf_tot);
            cur_sign = (inv & 1) ? -1 : 1;

            rec_pta(rec_pta, 0, 0, npta > 0 ? pta[0].count : 0);
            return;
        }
        const auto& fr = fb_rows[idx_b];
        auto& used = (fr.kind == 2) ? used_T : used_C;
        if (!used[static_cast<std::size_t>(fr.val)]) {
            used[static_cast<std::size_t>(fr.val)] = 1;
            ferm_choices[nfa + idx_b] = {fr.val, fr.kind, fr.tag};
            self(self, idx_b + 1);
            used[static_cast<std::size_t>(fr.val)] = 0;
        }
        for (std::size_t t = 0; t < nba; ++t) {
            if (ba[t].count == 0) continue;
            int fv = ba[t].val + fr.val;
            if (used[static_cast<std::size_t>(fv)]) continue;
            --ba[t].count;
            used[static_cast<std::size_t>(fv)] = 1;
            ferm_choices[nfa + idx_b] = {fv, fr.kind, fr.tag};
            self(self, idx_b + 1);
            used[static_cast<std::size_t>(fv)] = 0;
            ++ba[t].count;
        }
    };

    // Stage 1: pair fermionic (T/C) rows of left with 0 or bosonic part of right
    auto rec_fa = [&](auto&& self, std::size_t idx_a) -> void {
        if (idx_a == nfa) {
            rec_fb(rec_fb, 0);
            return;
        }
        const auto& fr = fa_rows[idx_a];
        auto& used = (fr.kind == 2) ? used_T : used_C;
        if (!used[static_cast<std::size_t>(fr.val)]) {
            used[static_cast<std::size_t>(fr.val)] = 1;
            ferm_choices[idx_a] = {fr.val, fr.kind, fr.tag};
            self(self, idx_a + 1);
            used[static_cast<std::size_t>(fr.val)] = 0;
        }
        for (std::size_t t = 0; t < nbb; ++t) {
            if (bb[t].count == 0) continue;
            int fv = fr.val + bb[t].val;
            if (used[static_cast<std::size_t>(fv)]) continue;
            --bb[t].count;
            used[static_cast<std::size_t>(fv)] = 1;
            ferm_choices[idx_a] = {fv, fr.kind, fr.tag};
            self(self, idx_a + 1);
            used[static_cast<std::size_t>(fv)] = 0;
            ++bb[t].count;
        }
    };

    rec_fa(rec_fa, 0);
}

N2Map n2_p_to_m_impl(const N2Spart& sp) {
    N2Map acc, next;
    if (sp.pt.empty() && sp.phi.empty() && sp.theta.empty() && sp.bos.empty()) {
        acc[N2Spart{}] = 1;
        return acc;
    }

    // Build switched rows in default mode=(1,2,3): priority TC=3 > T=2 > C=1 > B=0
    struct Row {
        int val;
        std::uint8_t kind;  // 3=TC, 2=T, 1=C, 0=B
    };
    std::vector<Row> rows;
    rows.reserve(sp.pt.size() + sp.phi.size() + sp.theta.size() + sp.bos.size());
    for (int v : sp.pt) rows.push_back({v, 3});
    for (int v : sp.phi) rows.push_back({v, 2});
    for (int v : sp.theta) rows.push_back({v, 1});
    for (int v : sp.bos) rows.push_back({v, 0});
    std::sort(rows.begin(), rows.end(), [](const Row& x, const Row& y) {
        if (x.val != y.val) return x.val > y.val;
        return x.kind > y.kind;
    });

    auto make_singleton = [](const Row& r) -> N2Spart {
        N2Spart s;
        if (r.kind == 3) s.pt.push_back(r.val);
        else if (r.kind == 2) s.phi.push_back(r.val);
        else if (r.kind == 1) s.theta.push_back(r.val);
        else s.bos.push_back(r.val);
        return s;
    };

    acc[make_singleton(rows.back())] = 1;
    for (std::size_t idx = rows.size() - 1; idx-- > 0;) {
        N2Spart left = make_singleton(rows[idx]);
        next.clear();
        for (const auto& [right, coeff] : acc) {
            if (coeff != 0) n2_monomial_product_into(left, right, coeff, next);
        }
        acc.swap(next);
    }
    return acc;
}

py::dict n2_map_to_py_dict(const N2Map& mp) {
    PyObject* d = PyDict_New();
    if (!d) throw py::error_already_set();
    py::dict guard = py::reinterpret_steal<py::dict>(d);
    for (const auto& [sp, coeff] : mp) {
        if (coeff == 0) continue;
        py::tuple key = n2_to_py_tuple(sp);
        py::object val = i128_to_py_int(coeff);
        if (PyDict_SetItem(d, key.ptr(), val.ptr()) < 0) throw py::error_already_set();
    }
    return guard;
}

}  // namespace

// ===========================================================================
// pybind11 Module Definition: superpoly._native
// ===========================================================================

PYBIND11_MODULE(_native, m) {
    m.doc() = "Compiled C++20 combinatorial engine for N=1 and N=2 symmetric superpolynomials.";

    // --- N=1 Superpartition combinatorics ---
    m.def(
        "n1_superpartitions",
        [](int n, int ferm_deg) {
            auto sparts = n1_superpartitions_impl(n, ferm_deg);
            PyObject* lst = PyList_New(static_cast<Py_ssize_t>(sparts.size()));
            if (!lst) throw py::error_already_set();
            py::list guard = py::reinterpret_steal<py::list>(lst);
            for (std::size_t i = 0; i < sparts.size(); ++i) {
                py::tuple t = n1_to_py_tuple(sparts[i]);
                PyList_SET_ITEM(lst, static_cast<Py_ssize_t>(i), t.release().ptr());
            }
            return guard;
        },
        py::arg("n"),
        py::arg("m"),
        "Return all N=1 superpartitions in sector (n, m), sorted largest-to-smallest in dominance order.");

    m.def(
        "n1_star",
        [](py::handle ferm, py::handle bos) {
            return int_vec_to_py_tuple(n1_star_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true)));
        },
        py::arg("ferm"),
        py::arg("bos"),
        "Return Lambda^* (ordinary partition obtained by removing circles).");

    m.def(
        "n1_circle_star",
        [](py::handle ferm, py::handle bos) {
            return int_vec_to_py_tuple(n1_circle_star_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true)));
        },
        py::arg("ferm"),
        py::arg("bos"),
        "Return Lambda^(*) (ordinary partition obtained by replacing circles with boxes).");

    m.def(
        "n1_conjugate",
        [](py::handle ferm, py::handle bos) {
            return n1_to_py_tuple(n1_conjugate_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true)));
        },
        py::arg("ferm"),
        py::arg("bos"),
        "Return the conjugate N=1 superpartition Lambda' as (ferm_tuple, bos_tuple).");

    m.def(
        "n1_dominance_compare",
        [](py::handle a_ferm, py::handle a_bos, py::handle b_ferm, py::handle b_bos) {
            return std::string(dom_cmp_to_str(n1_dom_cmp_impl(
                py_to_int_vec(a_ferm, false), py_to_int_vec(a_bos, true),
                py_to_int_vec(b_ferm, false), py_to_int_vec(b_bos, true))));
        },
        py::arg("a_ferm"),
        py::arg("a_bos"),
        py::arg("b_ferm"),
        py::arg("b_bos"),
        "Compare two N=1 superpartitions in dominance order: '==', '>', '<', or 'Non-comparable'.");

    m.def(
        "n1_bosonic_cells",
        [](py::handle ferm, py::handle bos) {
            auto cells = n1_bosonic_cells_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true));
            PyObject* lst = PyList_New(static_cast<Py_ssize_t>(cells.size()));
            if (!lst) throw py::error_already_set();
            py::list guard = py::reinterpret_steal<py::list>(lst);
            for (std::size_t i = 0; i < cells.size(); ++i) {
                PyObject* pair = PyTuple_New(2);
                if (!pair) throw py::error_already_set();
                PyTuple_SET_ITEM(pair, 0, PyLong_FromLong(cells[i].first));
                PyTuple_SET_ITEM(pair, 1, PyLong_FromLong(cells[i].second));
                PyList_SET_ITEM(lst, static_cast<Py_ssize_t>(i), pair);
            }
            return guard;
        },
        py::arg("ferm"),
        py::arg("bos"),
        "Return 1-indexed bosonic box cells B(Lambda).");

    m.def(
        "n1_fermionic_cells",
        [](py::handle ferm, py::handle bos) {
            auto cells = n1_fermionic_cells_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true));
            PyObject* lst = PyList_New(static_cast<Py_ssize_t>(cells.size()));
            if (!lst) throw py::error_already_set();
            py::list guard = py::reinterpret_steal<py::list>(lst);
            for (std::size_t i = 0; i < cells.size(); ++i) {
                PyObject* pair = PyTuple_New(2);
                if (!pair) throw py::error_already_set();
                PyTuple_SET_ITEM(pair, 0, PyLong_FromLong(cells[i].first));
                PyTuple_SET_ITEM(pair, 1, PyLong_FromLong(cells[i].second));
                PyList_SET_ITEM(lst, static_cast<Py_ssize_t>(i), pair);
            }
            return guard;
        },
        py::arg("ferm"),
        py::arg("bos"),
        "Return 1-indexed fermionic box cells F(Lambda).");

    m.def(
        "n1_zeta",
        [](py::handle ferm, py::handle bos) {
            return n1_zeta_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true));
        },
        py::arg("ferm"),
        py::arg("bos"),
        "Return the combinatorial box statistic zeta_Lambda.");

    // --- N=1 Hot Monomial & Classical Products ---
    m.def(
        "n1_monomial_product",
        [](py::handle a_ferm, py::handle a_bos, py::handle b_ferm, py::handle b_bos) {
            N1Spart left{py_to_int_vec(a_ferm, false), py_to_int_vec(a_bos, true)};
            N1Spart right{py_to_int_vec(b_ferm, false), py_to_int_vec(b_bos, true)};
            N1Map out;
            n1_monomial_product_into(left, right, 1, out);
            return n1_map_to_py_dict(out);
        },
        py::arg("a_ferm"),
        py::arg("a_bos"),
        py::arg("b_ferm"),
        py::arg("b_bos"),
        "Exact N=1 monomial product m_a * m_b -> dict[(ferm_tuple, bos_tuple), int].");

    m.def(
        "n1_p_to_m",
        [](py::handle ferm, py::handle bos) {
            return n1_map_to_py_dict(n1_p_to_m_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true)));
        },
        py::arg("ferm"),
        py::arg("bos"),
        "Expand N=1 power sum p_Lambda in the monomial basis -> dict[(ferm_tuple, bos_tuple), int].");

    m.def(
        "n1_e_to_m",
        [](py::handle ferm, py::handle bos) {
            return n1_map_to_py_dict(n1_e_to_m_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true)));
        },
        py::arg("ferm"),
        py::arg("bos"),
        "Expand N=1 elementary superfunction e_Lambda in the monomial basis -> dict[(ferm_tuple, bos_tuple), int].");

    m.def(
        "n1_h_to_m",
        [](py::handle ferm, py::handle bos) {
            return n1_map_to_py_dict(n1_h_to_m_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true)));
        },
        py::arg("ferm"),
        py::arg("bos"),
        "Expand N=1 homogeneous superfunction h_Lambda in the monomial basis -> dict[(ferm_tuple, bos_tuple), int].");

    m.def(
        "n1_monomial_poly_terms",
        [](py::handle ferm, py::handle bos, int n_vars) {
            return n1_monomial_poly_terms_impl(py_to_int_vec(ferm, false), py_to_int_vec(bos, true), n_vars);
        },
        py::arg("ferm"),
        py::arg("bos"),
        py::arg("n_vars"),
        "Expand m_Lambda in 2*n_vars variables -> dict[(theta_mask, x_exps_tuple), int].");

    // --- N=1 Super-Schur Pieri Strip Predicates & Multiplication ---
    m.def(
        "n1_is_horizontal_strip_I",
        [](py::handle om_ferm, py::handle om_bos, py::handle lam_ferm, py::handle lam_bos, bool ferm) {
            return n1_is_horizontal_strip_I_impl(
                py_to_int_vec(om_ferm, false), py_to_int_vec(om_bos, true),
                py_to_int_vec(lam_ferm, false), py_to_int_vec(lam_bos, true),
                ferm);
        },
        py::arg("om_ferm"),
        py::arg("om_bos"),
        py::arg("lam_ferm"),
        py::arg("lam_bos"),
        py::arg("ferm") = false,
        "Test RMI horizontal strip condition on Omega / Lambda; returns 0 if invalid, else Pieri sign (+1 or -1).");

    m.def(
        "n1_is_horizontal_strip_II",
        [](py::handle om_ferm, py::handle om_bos, py::handle lam_ferm, py::handle lam_bos, bool ferm) {
            return n1_is_horizontal_strip_II_impl(
                py_to_int_vec(om_ferm, false), py_to_int_vec(om_bos, true),
                py_to_int_vec(lam_ferm, false), py_to_int_vec(lam_bos, true),
                ferm);
        },
        py::arg("om_ferm"),
        py::arg("om_bos"),
        py::arg("lam_ferm"),
        py::arg("lam_bos"),
        py::arg("ferm") = false,
        "Test RMII horizontal strip condition on Omega / Lambda; returns 0 if invalid, else Pieri sign (+1 or -1).");

    m.def(
        "n1_pieri_h_on_s",
        [](py::handle lam_ferm, py::handle lam_bos, int r) {
            return n1_map_to_py_dict(n1_pieri_row_mult_impl(
                py_to_int_vec(lam_ferm, false), py_to_int_vec(lam_bos, true),
                r, false, n1_is_horizontal_strip_I_impl));
        },
        py::arg("lam_ferm"),
        py::arg("lam_bos"),
        py::arg("r"),
        "Exact Pieri expansion of s_Lambda * h_r in the s basis (RMI bosonic).");

    m.def(
        "n1_pieri_ptilde_on_s",
        [](py::handle lam_ferm, py::handle lam_bos, int r) {
            return n1_map_to_py_dict(n1_pieri_row_mult_impl(
                py_to_int_vec(lam_ferm, false), py_to_int_vec(lam_bos, true),
                r, true, n1_is_horizontal_strip_I_impl));
        },
        py::arg("lam_ferm"),
        py::arg("lam_bos"),
        py::arg("r"),
        "Exact Pieri expansion of s_Lambda * p_tilde_r in the s basis (RMI fermionic).");

    m.def(
        "n1_pieri_h_on_sstar",
        [](py::handle lam_ferm, py::handle lam_bos, int r) {
            return n1_map_to_py_dict(n1_pieri_row_mult_impl(
                py_to_int_vec(lam_ferm, false), py_to_int_vec(lam_bos, true),
                r, false, n1_is_horizontal_strip_II_impl));
        },
        py::arg("lam_ferm"),
        py::arg("lam_bos"),
        py::arg("r"),
        "Exact Pieri expansion of s*_Lambda * h_r in the s* basis (RMII bosonic).");

    m.def(
        "n1_pieri_htilde_on_sstar",
        [](py::handle lam_ferm, py::handle lam_bos, int r) {
            return n1_map_to_py_dict(n1_pieri_row_mult_impl(
                py_to_int_vec(lam_ferm, false), py_to_int_vec(lam_bos, true),
                r, true, n1_is_horizontal_strip_II_impl));
        },
        py::arg("lam_ferm"),
        py::arg("lam_bos"),
        py::arg("r"),
        "Exact Pieri expansion of s*_Lambda * h_tilde_r in the s* basis (RMII fermionic).");

    // --- N=2 Hot Combinatorics ---
    m.def(
        "n2_star_quatuor",
        [](py::handle spart, py::handle mode) {
            auto q = n2_star_quatuor_impl(py_to_n2_spart(spart), py_to_mode(mode));
            PyObject* quad = PyTuple_New(4);
            if (!quad) throw py::error_already_set();
            for (std::size_t k = 0; k < 4; ++k) {
                py::tuple tk = int_vec_to_py_tuple(q[k]);
                PyTuple_SET_ITEM(quad, static_cast<Py_ssize_t>(k), tk.release().ptr());
            }
            return py::reinterpret_steal<py::tuple>(quad);
        },
        py::arg("spart"),
        py::arg("mode") = py::make_tuple(1, 2, 3),
        "Return the N=2 star quatuor (Lambda^(0), Lambda^(1), Lambda^(2), Lambda^(3)) for a 4-tuple.");

    m.def(
        "n2_dominance_compare",
        [](py::handle a, py::handle b, py::handle mode) {
            return std::string(dom_cmp_to_str(n2_dom_cmp_impl(
                py_to_n2_spart(a), py_to_n2_spart(b), py_to_mode(mode))));
        },
        py::arg("a"),
        py::arg("b"),
        py::arg("mode") = py::make_tuple(1, 2, 3),
        "Compare two N=2 superpartition 4-tuples in dominance order for `mode`.");

    m.def(
        "n2_superpartitions",
        [](int n, int mbar, int mubar, int mbarbar, py::handle mode) {
            auto sparts = n2_superpartitions_impl(n, mbar, mubar, mbarbar, py_to_mode(mode));
            PyObject* lst = PyList_New(static_cast<Py_ssize_t>(sparts.size()));
            if (!lst) throw py::error_already_set();
            py::list guard = py::reinterpret_steal<py::list>(lst);
            for (std::size_t i = 0; i < sparts.size(); ++i) {
                py::tuple t = n2_to_py_tuple(sparts[i]);
                PyList_SET_ITEM(lst, static_cast<Py_ssize_t>(i), t.release().ptr());
            }
            return guard;
        },
        py::arg("n"),
        py::arg("mbar"),
        py::arg("mubar"),
        py::arg("mbarbar"),
        py::arg("mode") = py::make_tuple(1, 2, 3),
        "Return all N=2 superpartitions in sector (n, mbar, mubar, mbarbar) sorted by dominance.");

    m.def(
        "n2_monomial_product",
        [](py::handle a, py::handle b) {
            N2Map out;
            n2_monomial_product_into(py_to_n2_spart(a), py_to_n2_spart(b), 1, out);
            return n2_map_to_py_dict(out);
        },
        py::arg("a"),
        py::arg("b"),
        "Exact sector-preserving N=2 monomial product m_a * m_b -> dict[N2Spart4Tuple, int].");

    m.def(
        "n2_p_to_m",
        [](py::handle spart) {
            return n2_map_to_py_dict(n2_p_to_m_impl(py_to_n2_spart(spart)));
        },
        py::arg("spart"),
        "Expand N=2 power sum p_Lambda in the monomial basis -> dict[N2Spart4Tuple, int].");
}
