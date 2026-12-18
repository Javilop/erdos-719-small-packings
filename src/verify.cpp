// Standalone verifier. The only input is a proposed function on signatures.
// Any values are sound if all local checks succeed.
#ifdef NDEBUG
#error Run the verifier with assertions enabled.
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <mutex>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;

using Set = uint32_t;
using Family = array<Set, 8>;
using Code = uint64_t;
using Table = unordered_map<Code, int>;
int size_of(Set x) { return popcount(x); }
constexpr Set bit(int i) { return Set{1} << i; }
Set universe(const Family &a) {
    Set s = 0;
    for (Set x : a)
        s |= x;
    return s;
}
int overlaps(int count) {
    assert(count <= 2);
    return count == 2 ? 8 : count;
}
Code key(array<int, 8> d, int m) {
    sort(d.begin(), d.begin() + m);
    Code result = 0;
    for (int i = 0; i < m; ++i) {
        assert(0 <= d[i] && d[i] < 64);
        result = 64 * result + d[i];
    }
    return result;
}
int height(const Table &levels, array<int, 8> d, int m) {
    auto it = levels.find(key(d, m));
    return it == levels.end() ? 0 : it->second;
}

// For m <= 7 classify the incidence matrix by its ordered list of
// column types. A type is a binary mask of rows. Try every permutation
// within ties for (multiset of point degrees, weighted row degree).
using Columns = array<unsigned char, 16>;
Columns classify(const Family &a, int m) {
    assert(m <= 7);
    assert((universe(a) >> 16) == 0);
    int deg[16]{};
    array<Code, 8> ranks{};
    array<int, 8> order{};
    for (int i = 0; i < m; ++i)
        for (Set b = a[i]; b; b &= b - 1)
            ++deg[countr_zero(b)];
    for (int i = 0; i < m; ++i) {
        order[i] = i;
        for (Set b = a[i]; b; b &= b - 1)
            ranks[i] += Code(64) << (3 * deg[countr_zero(b)]);
        for (int j = 0; j < m; ++j)
            if (j != i)
                ranks[i] += overlaps(size_of(a[i] & a[j]));
    }
    auto less_rank = [&](int i, int j) { return ranks[i] < ranks[j]; };
    sort(order.begin(), order.begin() + m, less_rank);
    Columns best;
    best.fill(255);
    auto choose = [&](auto &recur, int pos) -> void {
        if (pos == m) {
            Columns col{};
            for (int i = 0; i < m; ++i)
                for (Set b = a[order[i]]; b; b &= b - 1)
                    col[countr_zero(b)] |= bit(i);
            sort(col.begin(), col.end(), greater<>());
            if (col < best)
                best = col;
            return;
        }
        int stop = pos + 1;
        while (stop < m && ranks[order[stop]] == ranks[order[pos]])
            ++stop;
        for (int i = pos; i < stop; ++i) {
            swap(order[pos], order[i]);
            recur(recur, pos + 1);
            swap(order[pos], order[i]);
        }
    };
    choose(choose, 0);
    return best;
}
Family rows(const Columns &c) {
    Family a{};
    for (int j = 0; j < 16; ++j)
        for (Set x = c[j]; x; x &= x - 1)
            a[countr_zero(x)] |= bit(j);
    return a;
}
template <class F> void extend(Family a, int m, F inspect) {
    // At m=8 a necessary condition is three old points in the new row.
    int n = size_of(universe(a));
    assert(universe(a) == bit(n) - 1 && n <= 16);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            for (int k = j + 1; k <= n; ++k)
                for (int l = k + 1; l <= n + (k == n && m < 8); ++l) {
                    Set x = bit(i) | bit(j) | bit(k) | bit(l);
                    bool valid = true, linked = false;
                    for (int t = 0; t < m - 1; ++t) {
                        int w = size_of(x & a[t]);
                        if (w >= 3) {
                            valid = false;
                            break;
                        }
                        linked |= (w == 2);
                    }
                    if (!valid || !linked)
                        continue;
                    a[m - 1] = x;
                    inspect(a);
                }
}
template <class X> void dedup(vector<X> &v) {
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
}
vector<Family> enlarge(const vector<Family> &last, int m, int nthreads) {
    vector<vector<Columns>> partial(nthreads);
    vector<thread> threads;
    for (int t = 0; t < nthreads; ++t)
        threads.emplace_back([&, t] {
            for (size_t j = t; j < last.size(); j += nthreads)
                extend(last[j], m,
                       [&](const Family &a) { partial[t].push_back(classify(a, m)); });
            dedup(partial[t]);
        });
    for (auto &t : threads)
        t.join();
    vector<Columns> all;
    for (auto &v : partial)
        all.insert(all.end(), v.begin(), v.end());
    dedup(all);
    vector<Family> result;
    result.reserve(all.size());
    for (const auto &c : all)
        result.push_back(rows(c));
    return result;
}

struct Graph {
    array<Set, 8> adj{}, shared{};
    array<int, 8> score{};
    void add(const Family &a, int i) {
        for (int j = 0; j < i; ++j) {
            Set s = a[i] & a[j];
            int d = size_of(s);
            score[i] += overlaps(d);
            score[j] += overlaps(d);
            if (d == 2) {
                adj[i] |= bit(j);
                adj[j] |= bit(i);
                shared[i] |= s;
                shared[j] |= s;
            }
        }
    }
    Graph(const Family &a, int m) {
        for (int i = 0; i < m; ++i)
            add(a, i);
    }
    bool connected(Set keep) const {
        Set reached = bit(countr_zero(keep)), queue = reached;
        while (queue) {
            int i = countr_zero(queue);
            queue ^= bit(i);
            queue |= adj[i] & keep & ~reached;
            reached |= queue;
        }
        return reached == keep;
    }
    bool last_is_eligible() const {
        for (auto s : shared)
            if (size_of(s) < 3)
                return false;
        // Test actual removability in the eight-row graph, even if a row
        // is a cut vertex in the seven-row parent.
        for (int i = 0; i < 7; ++i)
            if (score[i] > score[7] && connected(255 ^ bit(i)))
                return false;
        return true;
    }
};

// Variables 4i,...,4i+3 mean that the corresponding face is bought.
// Each connector is a positive clause on its incident faces.
struct Instance {
    const Family &a;
    const Table &table;
    const Graph &g;
    const int m, h;
    Set points;
    array<Set, 112> clauses{};
    int count = 0;
    Set required = 0;
    int costs[8][16]{};

    Instance(const Family &input, const Table &tab, const Graph &graph, int length)
        : a(input), table(tab), g(graph), m(length), h(height(tab, g.score, m)),
          points(universe(input)) {}
    static Set var(const Family &a, int i, Set missed) {
        assert(size_of(missed) == 1 && (a[i] & missed));
        return bit(4 * i + size_of((missed - 1) & a[i]));
    }
    // As two rows share at most two points, their four-sets have at most
    // four common neighbours. Thus at most 4 C(8,2)=112 distinct clauses.
    void obligations() {
        // Add an old point to each face, recording only at the first touched row.
        for (int i = 0; i < m; ++i) {
            Set elsewhere = 0;
            for (Set z = g.adj[i]; z; z &= z - 1)
                elsewhere |= a[countr_zero(z)];
            for (Set r = a[i]; r; r &= r - 1) {
                Set x = bit(countr_zero(r));
                Set base = a[i] ^ x;
                for (Set z = elsewhere & ~a[i]; z; z &= z - 1) {
                    Set b = base | bit(countr_zero(z));
                    Set clause = var(a, i, x);
                    for (Set y = g.adj[i]; y; y &= y - 1) {
                        int j = countr_zero(y);
                        Set missing = a[j] & ~b;
                        if (size_of(missing) != 1)
                            continue;
                        if (j < i) {
                            clause = 0;
                            break;
                        }
                        clause |= var(a, j, missing);
                    }
                    if (size_of(clause) >= 2) {
                        assert(count < 112);
                        clauses[count++] = clause;
                        required |= clause;
                    }
                }
            }
        }
        assert(count > 0);
    }
    // A replacement may only be private when its packing has level >= h.
    bool possible(int i, Set replacement) const {
        if (!h)
            return true;
        array<int, 8> d = g.score;
        d[i] = 0;
        for (int j = 0; j < m; ++j)
            if (j != i) {
                int after = size_of(replacement & a[j]);
                if (after > 2)
                    return false;
                int w = overlaps(after);
                d[j] += w - overlaps(size_of(a[i] & a[j]));
                d[i] += w;
            }
        return height(table, d, m) >= h;
    }
    bool can_peel() const {
        // Try buying all the connector labels at one row, at a cost of at most three.
        for (int i = 0; i < m; ++i) {
            Set union_points = g.shared[i];
            if (size_of(union_points) <= 2)
                return true;
        }
        return false;
    }
    bool peel_three(int i, Set labels) const {
        if (size_of(labels) != 3 || !h)
            return false;
        int j = 0;
        Set outside = (points | bit(21)) & ~a[i];
        for (Set x = a[i]; x; x &= x - 1, ++j)
            if (!(labels & bit(j))) {
                for (Set b = outside; b; b &= b - 1)
                    if (possible(i, (a[i] ^ bit(countr_zero(x))) | bit(countr_zero(b))))
                        return false;
                return true;
            }
        abort();
    }
    void prices(int i) {
        // For each v, record the full mask of possible omissions.
        // The direct cost is the number bought plus the number of pairs
        // (one last singleton allowed) still needed in the five-point top.
        array<bool, 16> seen{};
        assert(!(points & bit(21)));
        if (!h)
            seen[15] = true;
        else
            for (Set y = (points | bit(21)) & ~a[i]; y; y &= y - 1) {
                int mask = 0, j = 0;
                for (Set x = a[i]; x; x &= x - 1, ++j) {
                    Set r = (a[i] ^ bit(countr_zero(x))) | bit(countr_zero(y));
                    if (possible(i, r))
                        mask |= 1 << j;
                }
                seen[mask] = true;
            }
        for (int b = 0; b < 16; ++b) {
            int total = max(1, size_of(b));
            for (int z = 0; z < 16; ++z)
                if (seen[z]) {
                    int left = size_of(z & ~b) + (b == 0);
                    total = max(total, size_of(b) + left / 2 + left % 2);
                }
            costs[i][b] = total;
        }
    }
    // At every leaf accepted by this search, recompute the full price
    // and check the chosen labels against every connector.
    bool branch(Set chosen, int total, int start) const {
        if (total > 3 * m)
            return false;
        while (start < count && (chosen & clauses[start]))
            ++start;
        if (start == count) {
            int price = 0;
            for (int i = 0; i < m; ++i)
                price += costs[i][(chosen >> (4 * i)) & 15];
            assert(price == total);
            for (int j = 0; j < count; ++j)
                assert(clauses[j] & chosen);
            return true;
        }
        for (Set options = clauses[start]; options; options &= options - 1) {
            int p = countr_zero(options), i = p / 4;
            int from = (chosen >> (4 * i)) & 15;
            int to = from | bit(p % 4);
            int next = total - costs[i][from] + costs[i][to];
            if (branch(chosen | bit(p), next, start + 1))
                return true;
        }
        return false;
    }
    bool check() {
        if (can_peel())
            return true;
        obligations();
        for (int i = 0; i < m; ++i) {
            Set r = (required >> (4 * i)) & 15;
            if (size_of(r) <= 2 || peel_three(i, r))
                return true;
        }
        int base = 0;
        for (int i = 0; i < m; ++i) {
            prices(i);
            if (costs[i][(required >> (4 * i)) & 15] <= 3)
                return true;
            base += costs[i][0];
        }
        return branch(0, base, 0);
    }
};

void verify(const Family &a, const Graph &g, const Table &t, int m) {
    Instance test(a, t, g, m);
    if (!test.check()) {
        // Multiple workers can reject at once. Only the first reports, and
        // no global I/O objects are destroyed while other workers are active.
        static mutex rejection;
        const lock_guard<mutex> lock(rejection);
        cerr << "REJECT m=" << m << " signature=" << key(g.score, m) << " level=" << test.h
             << ", rows";
        for (int j = 0; j < m; ++j)
            cerr << " " << a[j];
        cerr << endl;
        std::_Exit(1);  // endl above flushed the complete diagnostic.
    }
}
int main(int argc, char **argv) {
    if (argc != 3) {
        cerr << "Usage: verify levels.txt thread_count\n";
        return 2;
    }
    const int nt = stoi(argv[2]);
    assert(nt >= 1 && nt <= 32);
    array<Table, 9> tab;
    ifstream input(argv[1]);
    if (!input)
        return 2;
    int m, h;
    Code k;
    while (input >> m) {
        if (m < 2 || m > 8 || !(input >> k >> h) || h <= 0 || !tab[m].emplace(k, h).second)
            return 2;
    }
    if (!input.eof())
        return 2;
    auto time0 = chrono::steady_clock::now();
    auto sec = [&] {
        return chrono::duration<double>(chrono::steady_clock::now() - time0).count();
    };
    vector<Family> prev{Family{15}};
    for (m = 2; m <= 7; ++m) {
        constexpr size_t counts[] = {0, 1, 1, 6, 39, 568, 17421, 897273};
        prev = enlarge(prev, m, nt);
        assert(prev.size() == counts[m]);
        vector<thread> threads;
        for (int t = 0; t < nt; ++t)
            threads.emplace_back([&, t] {
                for (size_t j = t; j < prev.size(); j += nt) {
                    const Family &a = prev[j];
                    Graph g(a, m);
                    assert(g.connected(bit(m) - 1));
                    for (int i = 0; i < m; ++i)
                        assert(size_of(a[i]) == 4);
                    verify(a, g, tab[m], m);
                }
            });
        for (auto &t : threads)
            t.join();
        cout << m << " checked " << prev.size() << " in " << sec() << " s" << endl;
    }
    atomic<size_t> head{0}, selected{0};
    vector<thread> jobs;
    for (int t = 0; t < nt; ++t)
        jobs.emplace_back([&] {
            size_t local = 0;
            for (;;) {
                size_t first = head.fetch_add(32);
                if (first >= prev.size())
                    break;
                for (size_t j = first; j < min(first + 32, prev.size()); ++j) {
                    Graph parent(prev[j], 7);
                    extend(prev[j], 8, [&](const Family &a) {
                        Graph g = parent;
                        g.add(a, 7);
                        if (!g.last_is_eligible())
                            return;
                        ++local;
                        verify(a, g, tab[8], 8);
                    });
                }
            }
            selected += local;
        });
    for (auto &t : jobs)
        t.join();
    cout << "8 checked " << selected << " presentations in " << sec() << " s" << endl;
    assert(selected == 11098702);
    cout << "PASS. All local checks for m=2 through m=8." << endl;
}
