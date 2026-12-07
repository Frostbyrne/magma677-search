"""Search for a finite magma satisfying E677 but not E255, as an extension G x M of a
677+255 base magma G with arbitrary (nonlinear) fibre operations op_{x,y} : M x M -> M.

(x,s) <> (y,t) := (x<>y, op_{x,y}(s,t)).
E677 on G x M  <=>  for all x,y in G, s,t in M:
   s = op_{y, Linv_y x}( t, op_{x, (y<>x)<>y}( s, op_{y<>x, y}( op_{y,x}(t,s), t ) ) )
E255 fails at (x0, 0) iff for all t: op_{y0,x0}(t, 0) != 0 where y0 <> x0 = x0 in G.
"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc


def solve(g, m, x0, timeout_note=""):
    n = len(g)
    Linv = [[None] * n for _ in range(n)]
    for y in range(n):
        for z in range(n):
            Linv[y][g[y][z]] = z
    y0s = [y for y in range(n) if g[y][x0] == x0]
    assert len(y0s) == 1, y0s
    y0 = y0s[0]
    pairs = {}
    def P(a, b):
        return a * n + b
    nv = [0]
    def new():
        nv[0] += 1
        return nv[0]
    # op[p][s][t][v]
    op = [[[[new() for v in range(m)] for t in range(m)] for s in range(m)] for p in range(n * n)]
    S = Cadical153()
    for p in range(n * n):
        for s in range(m):
            for t in range(m):
                lits = op[p][s][t]
                S.add_clause(lits)
                for i in range(m):
                    for j in range(i + 1, m):
                        S.add_clause([-lits[i], -lits[j]])
    ncl = 0
    for x in range(n):
        for y in range(n):
            A = P(y, x); yx = g[y][x]
            B = P(yx, y); u2 = g[yx][y]
            C = P(x, u2)
            D = P(y, Linv[y][x])
            for s in range(m):
                for t in range(m):
                    U = [new() for _ in range(m)]
                    W = [new() for _ in range(m)]
                    Z = [new() for _ in range(m)]
                    for u in range(m):
                        S.add_clause([-op[A][t][s][u], U[u]])
                        for w in range(m):
                            S.add_clause([-U[u], -op[B][u][t][w], W[w]])
                    for w in range(m):
                        for z in range(m):
                            S.add_clause([-W[w], -op[C][s][w][z], Z[z]])
                    for z in range(m):
                        S.add_clause([-Z[z], op[D][t][z][s]])
                    ncl += 1
    # failure of 255 at (x0, 0)
    for t in range(m):
        S.add_clause([-op[P(y0, x0)][t][0][0]])
    t0 = time.time()
    ok = S.solve()
    dt = time.time() - t0
    model = None
    if ok:
        mod = set(l for l in S.get_model() if l > 0)
        model = [[[[v for v in range(m) if op[p][s][t][v] in mod][0] for t in range(m)] for s in range(m)] for p in range(n * n)]
    return ok, dt, model, y0


def full_table(g, m, model):
    n = len(g)
    N = n * m
    T = [[0] * N for _ in range(N)]
    for x in range(n):
        for s in range(m):
            for y in range(n):
                for t in range(m):
                    T[x * m + s][y * m + t] = g[x][y] * m + model[x * n + y][s][t]
    return T


def check(T):
    N = len(T)
    e677 = all(T[y][T[x][T[T[y][x]][y]]] == x for x in range(N) for y in range(N))
    e255 = all(T[T[T[x][x]][x]][x] == x for x in range(N))
    return e677, e255


if __name__ == "__main__":
    n, a, b, c = map(int, sys.argv[1:5])
    ms = list(map(int, sys.argv[5].split(","))) if len(sys.argv) > 5 else [2, 3]
    g = [[(a * x + b * y + c) % n for y in range(n)] for x in range(n)]
    assert all(g[y][g[x][g[g[y][x]][y]]] == x for x in range(n) for y in range(n)), "base not 677"
    for m in ms:
        for x0 in range(n):
            if g[x0][x0] == x0:
                continue
            ok, dt, model, y0 = solve(g, m, x0)
            print(f"base Z{n} {a}x+{b}y+{c}  |M|={m} x0={x0} y0={y0}: {'SAT' if ok else 'UNSAT'} ({dt:.1f}s)", flush=True)
            if ok:
                T = full_table(g, m, model)
                print("CHECK (677, 255):", check(T))
                print("TABLE", T)
                sys.exit(0)
            if x0 >= 2: break
