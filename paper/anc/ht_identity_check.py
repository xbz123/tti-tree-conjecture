"""Check HT(T) = (n-1) W(T) + TTI(T) for trees, and HT(T) <= HT(P_n) with equality only for P_n.
HT(G) = sum_{u<v} max(H(u,v), H(v,u)), H = expected hitting time of simple random walk, computed by
solving the linear system directly (independent of the identity being tested)."""
import sys, random, itertools
from fractions import Fraction
import numpy as np
import networkx as nx

def hitting_matrix_float(G):
    nodes = list(G.nodes()); n = len(nodes); idx = {v: i for i, v in enumerate(nodes)}
    P = np.zeros((n, n))
    for v in nodes:
        d = G.degree(v)
        for w in G.neighbors(v): P[idx[v], idx[w]] = 1.0 / d
    H = np.zeros((n, n))
    for t in range(n):
        keep = [i for i in range(n) if i != t]
        M = np.eye(n - 1) - P[np.ix_(keep, keep)]
        h = np.linalg.solve(M, np.ones(n - 1))
        for k, i in enumerate(keep): H[i, t] = h[k]
    return H, idx

def hitting_matrix_exact(G):
    import sympy as sp
    nodes = list(G.nodes()); n = len(nodes); idx = {v: i for i, v in enumerate(nodes)}
    H = [[Fraction(0)] * n for _ in range(n)]
    for t in range(n):
        keep = [i for i in range(n) if i != t]
        M = sp.zeros(n - 1, n - 1); rhs = sp.ones(n - 1, 1)
        for a, i in enumerate(keep):
            v = nodes[i]; d = G.degree(v); M[a, a] = 1
            for w in G.neighbors(v):
                j = idx[w]
                if j != t: M[a, keep.index(j)] -= sp.Rational(1, d)
        sol = M.LUsolve(rhs)
        for a, i in enumerate(keep): H[i][t] = Fraction(int(sp.fraction(sol[a])[0]), int(sp.fraction(sol[a])[1]))
    return H, idx

def W_TTI(G):
    D = dict(nx.all_pairs_shortest_path_length(G))
    nodes = list(G.nodes())
    sig = {v: sum(D[v].values()) for v in nodes}
    W = sum(sig.values()) // 2
    TTI = sum(abs(sig[u] - sig[v]) for u, v in itertools.combinations(nodes, 2))
    return W, TTI

def HT_float(G):
    H, idx = hitting_matrix_float(G); nodes = list(G.nodes())
    return sum(max(H[idx[u], idx[v]], H[idx[v], idx[u]]) for u, v in itertools.combinations(nodes, 2))

def HT_exact(G):
    H, idx = hitting_matrix_exact(G); nodes = list(G.nodes())
    return sum(max(H[idx[u]][idx[v]], H[idx[v]][idx[u]]) for u, v in itertools.combinations(nodes, 2))

if __name__ == "__main__":
    nmax_all = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    total = 0; maxdev = 0.0
    # exact rational check, all trees n <= 9
    for n in range(2, 10):
        for T in nx.nonisomorphic_trees(n):
            W, A = W_TTI(T)
            assert HT_exact(T) == (n - 1) * W + A, (n, list(T.edges()))
            total += 1
    print(f"exact rational identity: all trees 2<=n<=9 ({total} trees) OK", flush=True)
    for n in range(10, nmax_all + 1):
        P = nx.path_graph(n); Wp, Ap = W_TTI(P); htp = (n - 1) * Wp + Ap
        cnt = 0; best = None
        for T in nx.nonisomorphic_trees(n):
            W, A = W_TTI(T); val = (n - 1) * W + A
            dev = abs(HT_float(T) - val) / val; maxdev = max(maxdev, dev)
            assert dev < 1e-9, (n, dev)
            if not nx.is_isomorphic(T, P): assert val < htp, (n, list(T.edges()))
            cnt += 1
        print(f"n={n}: {cnt} trees, identity OK (float, rel.err<1e-9), HT(T)<HT(P_n) for every non-path tree; HT(P_n)={htp}", flush=True)
    random.seed(1)
    for n in [30, 60, 100, 150]:
        P = nx.path_graph(n); Wp, Ap = W_TTI(P); htp = (n - 1) * Wp + Ap
        for _ in range(40):
            T = nx.from_prufer_sequence([random.randrange(n) for _ in range(n - 2)])
            W, A = W_TTI(T); val = (n - 1) * W + A
            dev = abs(HT_float(T) - val) / val; maxdev = max(maxdev, dev); assert dev < 1e-8, (n, dev)
            assert val <= htp
        print(f"n={n}: 40 random trees, identity OK", flush=True)
    print(f"max relative deviation (float) = {maxdev:.2e}")
