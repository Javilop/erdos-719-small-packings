// Generate a level certificate for packing sizes two through eight.
// This optional search is not used by the independent verifier.
#ifdef NDEBUG
#error Assertions are needed
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using B = uint32_t;
constexpr int MAX_NODES = 8, MAX_POINTS = 2 * MAX_NODES + 3;
using Packing = array<B, MAX_NODES>;
using Tm = chrono::steady_clock;
int wt(B a) { return popcount(a); }
B one(B x) { return x & (-x); }
B low(int i) { return (B(1) << i) - 1; }
B ground(const Packing &p) {
    B v = 0;
    for (B a : p)
        v |= a;
    return v;
}
struct Cells {
    int n;
    B g[MAX_POINTS];
};
struct Canonical {
    // At depth d points are in ordered classes according to the first d rows.
    // Split each class into points in the next row first, then those outside.
    int m;
    const Packing &p;
    Packing best, code;
    B group[MAX_NODES];
    explicit Canonical(const Packing &q, int rows) : m(rows), p(q) {
        B all = ground(p);
        assert(wt(all) <= MAX_POINTS);
        best.fill(~B(0));
        code.fill(0);
        // Initial invariant groups save time on asymmetric packings.
        int desc[MAX_NODES] = {};
        for (int i = 0; i < m; i++) {
            int d = 0;
            for (int j = 0; j < m; j++)
                d += 1 << (4 * wt(p[i] & p[j]));
            desc[i] = d;
        }
        array<int, MAX_NODES> key{};
        copy(desc, desc + m, key.begin());
        sort(key.begin(), key.begin() + m);
        for (int i = 0; i < m; i++) {
            group[i] = 0;
            for (int j = 0; j < m; j++)
                if (desc[j] == key[i])
                    group[i] |= 1u << j;
        }
        Cells c{};
        c.n = 1;
        c.g[0] = all;
        rec(0, low(m), c);
    }
    void rec(int d, B avail, const Cells &c) {
        if (!avail) {
            if (code < best)
                best = code;
            return;
        }
        B smallest = ~B(0), ties = 0;
        for (B x = avail & group[d]; x; x -= one(x)) {
            B a = p[countr_zero(x)];
            int at = 0;
            B score = 0;
            for (int j = 0; j < c.n; j++) {
                score |= low(wt(c.g[j] & a)) << at;
                at += wt(c.g[j]);
            }
            if (score < smallest) {
                smallest = score;
                ties = 0;
            }
            if (score == smallest)
                ties |= one(x);
        }
        assert(ties);
        code[d] = smallest;
        if (!lexicographical_compare(best.begin(), best.begin() + d + 1, code.begin(),
                                     code.begin() + d + 1)) {
            for (B x = ties; x; x -= one(x)) {
                B a = p[countr_zero(x)];
                Cells next{};
                next.n = 0;
                for (int j = 0; j < c.n; j++) {
                    B u = c.g[j] & a, v = c.g[j] & ~a;
                    if (u)
                        next.g[next.n++] = u;
                    if (v)
                        next.g[next.n++] = v;
                }
                rec(d + 1, avail ^ one(x), next);
            }
        }
        code[d] = 0;
    }
};
template <class T> void compact(vector<T> &v) {
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
}
bool connected(const Packing &p, int m) {
    B seen = 1, queue = 1;
    while (queue) {
        int i = countr_zero(queue);
        queue -= one(queue);
        for (B b = low(m) ^ seen; b; b -= one(b)) {
            int j = countr_zero(b);
            if (wt(p[i] & p[j]) == 2) {
                seen |= one(b);
                queue |= one(b);
            }
        }
    }
    return seen == low(m);
}
template <class F> void expansions(Packing p, int m, F put) {
    int n = wt(ground(p));
    assert(ground(p) == low(n));
    for (B x = 15; x < (1u << (n + 2));) {
        B b = one(x), a = x + b, h = x;
        x = a | (((x ^ a) >> 2) / b);
        if (h >> (n + 1) && !(h & (B(1) << n)))
            continue;
        int touch = 0;
        for (int j = 0; j < m - 1; j++) {
            int d = wt(p[j] & h);
            if (d > 2) {
                touch = -1;
                break;
            }
            if (d == 2)
                touch++;
        }
        if (touch <= 0)
            continue;
        p[m - 1] = h;
        put(p);
    }
}
vector<Packing> grow(const vector<Packing> &old, int m, int nt) {
    vector<thread> threads;
    vector<vector<Packing>> G(nt);
    for (int t = 0; t < nt; t++)
        threads.emplace_back([&, t] {
            for (size_t j = t; j < old.size(); j += nt)
                expansions(old[j], m,
                           [&](const Packing &p) { G[t].push_back(Canonical(p, m).best); });
            compact(G[t]);
        });
    for (auto &th : threads)
        th.join();
    vector<Packing> all;
    for (auto &g : G)
        all.insert(all.end(), g.begin(), g.end());
    compact(all);
    return all;
}
// Costs for the private neighbours and finite elimination on the packings.
using Key = uint64_t;
using Bits = __uint128_t;
struct HashKey {
    size_t operator()(Key z) const {
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
        return z ^ (z >> 31);
    }
};
using Keys = unordered_set<Key, HashKey>;
// A row contributes the digit 8 d2 + d1, stored in six bits.
int digits(const Packing &p, int m, int i) {
    int w = 0;
    for (int j = 0; j < m; j++)
        if (i != j) {
            int n = wt(p[j] & p[i]);
            w += (n == 2 ? 8 : n);
        }
    return w;
}
Key sig(const Packing &p, int m) {
    unsigned char a[MAX_NODES];
    for (int i = 0; i < m; i++)
        a[i] = digits(p, m, i);
    sort(a, a + m);
    Key k = 0;
    for (int i = 0; i < m; i++)
        k = (k << 6) | a[i];
    return k;
}
// Search for a choice of one payment mask per row. Bitsets store
// the obligations discharged by each choice, including multi-row hits.
struct Moves {
    int m;
    const Packing &p;
    B g;
    struct Candidate {
        Bits hits;
        int cost;
    };
    struct List {
        int len = 0;
        Candidate c[16];
        Bits active = 0;
        int mincost = 4;
    };
    List choices[MAX_NODES]{};
    Bits all = 0, remain[MAX_NODES + 1]{};
    int minimum[MAX_NODES + 1]{};
    Moves(const Packing &q, int rows) : m(rows), p(q), g(ground(q)) {}
    template <typename Allowed> vector<B> possibles(int i, Allowed allowed) const {
        // Nonempty rows give the possible omissions grouped by the new point.
        vector<B> ds;
        B fresh = one(~g);
        for (B d = (g | fresh) ^ p[i]; d; d -= one(d)) {
            B v = one(d), support = 0;
            for (B r = p[i]; r; r -= one(r)) {
                B a = one(r), t = (p[i] ^ a) | v;
                bool ok = true;
                for (int j = 0; j < m; j++)
                    if (i != j && wt(t & p[j]) > 2) {
                        ok = false;
                        break;
                    }
                if (!ok)
                    continue;
                Packing alt = p;
                alt[i] = t;
                if (allowed(alt))
                    support |= a;
            }
            if (support)
                ds.push_back(support);
        }
        return ds;
    }
    void build(const Keys *keep) {
        // Duplicate connectors can be kept as separate obligations.
        Bits masks[MAX_NODES][MAX_POINTS]{};
        int count = 0;
        for (int i = 0; i < m; i++)
            for (int j = 0; j < i; j++) {
                B both = p[i] & p[j];
                if (wt(both) != 2)
                    continue;
                for (B a = p[i] ^ both; a; a -= one(a))
                    for (B b = p[j] ^ both; b; b -= one(b)) {
                        B u = both | one(a) | one(b);
                        assert(count < 128);
                        Bits k = Bits(1) << count++;
                        all |= k;
                        for (int l = 0; l < m; l++) {
                            B f = p[l] & ~u;
                            if (wt(f) == 1)
                                masks[l][countr_zero(f)] |= k;
                        }
                    }
            }
        for (int i = 0; i < m; i++) {
            List &v = choices[i];
            vector<B> ds;
            if (keep)
                ds = possibles(
                    i, [&](const Packing &alt) { return keep->count(sig(alt, m)) != 0; });
            for (B a = p[i];; a = (a - 1) & p[i]) {
                if (keep || wt(a) == 2) {
                    int cost = keep ? max(1, wt(a)) : 3;
                    for (B f : ds) {
                        int e = wt(f & ~a);
                        cost = max(cost, wt(a) + (e + 1 + (a == 0)) / 2);
                    }
                    Bits h = 0;
                    for (B b = a; b; b -= one(b))
                        h |= masks[i][countr_zero(b)];
                    // Discard masks whose obligations can be met at equal or lower cost.
                    bool use = true;
                    for (int j = v.len - 1; j >= 0; j--) {
                        Candidate c = v.c[j];
                        if (c.cost <= cost && !(h & ~c.hits)) {
                            use = false;
                            break;
                        }
                        if (cost <= c.cost && !(c.hits & ~h))
                            v.c[j] = v.c[--v.len];
                    }
                    if (use)
                        v.c[v.len++] = {h, cost};
                }
                if (!a)
                    break;
            }
            assert(v.len > 0);
            for (int j = 0; j < v.len; j++) {
                v.active |= v.c[j].hits;
                v.mincost = min(v.mincost, v.c[j].cost);
            }
            sort(v.c, v.c + v.len, [](Candidate a, Candidate b) { return a.cost < b.cost; });
        }
        for (int i = m - 1; i >= 0; i--) {
            int where = i;
            int best = -1;
            for (int j = i; j >= 0; j--) {
                Bits d = choices[j].active & ~remain[i + 1];
                int w = 100 * (popcount((uint64_t)d) + popcount((uint64_t)(d >> 64))) +
                        choices[j].len;
                if (w > best) {
                    best = w;
                    where = j;
                }
            }
            if (i != where)
                swap(choices[i], choices[where]);
            minimum[i] = minimum[i + 1] + choices[i].mincost;
            remain[i] = remain[i + 1] | choices[i].active;
        }
    }
    bool search(int i, Bits todo, int money) {
        if (money < minimum[i] || (todo & ~remain[i]))
            return false;
        if (i == m)
            return true;
        const List &v = choices[i];
        for (int j = 0; j < v.len; j++) {
            const Candidate &a = v.c[j];
            if (money - a.cost < minimum[i + 1])
                break;
            if (search(i + 1, todo & ~a.hits, money - a.cost))
                return true;
        }
        return false;
    }
};
bool fails(const Packing &p, int m, const Keys *keep) {
    Moves w(p, m);
    w.build(keep);
    {
        for (int i = 0; i < m; i++) {
            const auto &v = w.choices[i];
            for (int j = 0; j < v.len; j++)
                if (v.c[j].hits == v.active && v.c[j].cost <= 3)
                    return false;
        }
    }
    return !w.search(0, w.all, 3 * m);
}
vector<Packing> step(const vector<Packing> &L, int m, int nt, const Keys *levels) {
    vector<unsigned char> flag(L.size());
    vector<thread> threads;
    for (int i = 0; i < nt; i++)
        threads.emplace_back([&, i] {
            for (size_t j = i; j < L.size(); j += nt)
                flag[j] = fails(L[j], m, levels);
        });
    for (auto &t : threads)
        t.join();
    vector<Packing> R;
    for (size_t j = 0; j < L.size(); j++)
        if (flag[j])
            R.push_back(L[j]);
    return R;
}

// Pack eight rows in 144 bits to limit peak memory during generation.
using Record = array<uint32_t, 5>;
Record zip(const Packing &p) {
    Record r{};
    for (int i = 0; i < 8; i++) {
        assert(p[i] < 1u << 18);
        int j = (i * 18) / 32, off = (i * 18) % 32;
        r[j] |= p[i] << off;
        if (off > 14)
            r[j + 1] |= p[i] >> (32 - off);
    }
    return r;
}
Packing unpack(const Record &r) {
    Packing p{};
    for (int i = 0; i < 8; i++) {
        int j = i * 18 / 32, off = i * 18 % 32;
        p[i] = r[j] >> off;
        if (off > 14)
            p[i] |= r[j + 1] << (32 - off);
        p[i] &= low(18);
    }
    return p;
}
// Select a sufficient sublist of last extensions. Only non-cut
// vertices of the parent are used for comparisons in this generator.
struct Info {
    int m;
    B ne[8]{}, shared[8]{}, check = 0;
    int score[8]{};
    explicit Info(const Packing &p, int prev = 7) : m(prev) {
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < m; j++)
                if (wt(p[i] & p[j]) == 2) {
                    ne[i] |= 1u << j;
                    shared[i] |= p[i] & p[j];
                }
            score[i] = digits(p, m, i);
        }
        // Every non-cut vertex of the parent stays removable when the extra member has two
        // neighbours.
        for (int i = 0; i < m; i++) {
            B want = low(m) ^ (1u << i), cur = one(want);
            for (;;) {
                B a = cur;
                for (B x = cur; x; x -= one(x))
                    a |= ne[countr_zero(x)];
                a &= want;
                if (cur == a)
                    break;
                cur = a;
            }
            if (cur == want)
                check |= 1u << i;
        }
    }
    bool take(const Packing &p) const {
        int sc = digits(p, m + 1, m);
        if (sc < 16)
            return false;
        B touch = 0;
        for (int i = 0; i < m; i++) {
            B r = p[i] & p[m];
            int d = wt(r);
            if ((check >> i & 1) && score[i] + (d == 2 ? 8 : d) > sc)
                return false;
            B h = 0;
            if (d == 2) {
                h = r;
                touch |= r;
            }
            if (wt(shared[i] | h) < 3)
                return false;
        }
        return wt(touch) >= 3;
    }
};

vector<Record> grow_eight(const vector<Packing> &L, int nt) {
    auto start = Tm::now();
    atomic<size_t> pos{0}, hits{0}, bad{0}, test{0};
    vector<thread> th;
    mutex lock;
    vector<Record> result;
    for (int i = 0; i < nt; i++)
        th.emplace_back([&] {
            vector<Record> buf;
            buf.reserve(65536);
            auto send = [&]() {
                if (buf.empty())
                    return;
                lock_guard<mutex> lk(lock);
                result.insert(result.end(), buf.begin(), buf.end());
                buf.clear();
            };
            for (;;) {
                auto st = pos.fetch_add(128);
                if (st >= L.size())
                    break;
                size_t cnt = 0, no = 0, a0 = 0;
                for (size_t j = st; j < min(st + 128, L.size()); ++j) {
                    Info x(L[j]);
                    expansions(L[j], 8, [&](const Packing &p) {
                        a0++;
                        if (!x.take(p))
                            return;
                        cnt++;
                        if (!fails(p, 8, nullptr))
                            return;
                        no++;
                        auto r = zip(p);
                        assert(p == unpack(r));
                        buf.push_back(r);
                        if (buf.size() == 65536)
                            send();
                    });
                }
                hits += cnt;
                bad += no;
                test += a0;
            }
            send();
        });
    for (auto &t : th)
        t.join();
    cout << "8 expanded " << test << " selected " << hits << " fail " << bad << " sec "
         << chrono::duration<double>(Tm::now() - start).count() << endl;
    assert(result.size() == bad);
    return result;
}

// Level is the last positive round in which the signature is present.
map<pair<int, Key>, int> rank_table;
void stamp(int m, int d, const Keys &keys) {
    for (auto k : keys)
        rank_table[{m, k}] = d;
}
bool eliminate(vector<Packing> l, int m, int nt) {
    int d = 0;
    while (l.size()) {
        Keys k;
        if (d) {
            for (const auto &p : l)
                k.insert(sig(p, m));
            stamp(m, d, k);
        }
        auto r = step(l, m, nt, d ? &k : nullptr);
        cout << m << " round " << d << " " << l.size() << " -> " << r.size() << endl;
        if (r.size() == l.size() && d > 0)
            return false;
        l.swap(r);
        ++d;
    }
    return true;
}

bool eliminate_eight(vector<Record> R, int nt) {
    const int m = 8;
    int n = 0;
    while (R.size()) {
        auto st = Tm::now();
        Keys keys;
        for (auto &r : R)
            keys.insert(sig(unpack(r), 8));
        stamp(m, n + 1, keys);
        vector<unsigned char> pass(R.size());
        atomic<size_t> pos{0};
        vector<thread> th;
        for (int t = 0; t < nt; t++)
            th.emplace_back([&] {
                for (;;) {
                    size_t start = pos.fetch_add(256);
                    if (start >= R.size())
                        return;
                    for (size_t j = start; j < min(start + 256, R.size()); j++)
                        pass[j] = fails(unpack(R[j]), 8, &keys);
                }
            });
        for (auto &t : th)
            t.join();
        size_t k = 0;
        for (size_t j = 0; j < R.size(); j++)
            if (pass[j])
                R[k++] = R[j];
        cout << "round " << ++n << " signatures " << keys.size() << " candidates " << R.size()
             << " -> " << k << " sec " << chrono::duration<double>(Tm::now() - st).count()
             << endl;
        bool same = (k == R.size());
        R.resize(k);
        if (same)
            return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        cerr << "Usage: generate thread_count\\n";
        return 2;
    }
    int nt = stoi(argv[1]);
    assert(nt > 0 && nt <= 32);
    vector<Packing> L{Packing{15}};
    for (int m = 2; m <= 7; m++) {
        L = grow(L, m, nt);
        for (const auto &p : L)
            assert(connected(p, m) && Canonical(p, m).best == p);
        if (!eliminate(L, m, nt))
            return 1;
    }
    if (!eliminate_eight(grow_eight(L, nt), nt))
        return 1;
    ofstream rec("generated.txt");
    rec.exceptions(ios_base::failbit | ios_base::badbit);
    for (auto [key, d] : rank_table)
        rec << key.first << " " << key.second << " " << d << "\n";
    rec.close();
    cout << "PASS. Positive levels: " << rank_table.size() << endl;
}
