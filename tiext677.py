"""Translation-invariant extensions of a translation-invariant 677 base on Z_n.

Base: x<>y = a x + b y + c (mod n) with a + b = 1 (translation-invariant), c != 0 (no idempotents).
Extension on Z_n x M: (x,s) <> (y,t) = (x<>y, op_{y-x}(s,t)): fibre ops depend only on the difference,
so the whole magma is invariant under translation (x,s) -> (x+k, s).
E677 <=> for all delta, s, t:  s = op_{dD}(t, op_{dC}(s, op_{dB}(op_{dA}(t,s), t)))   (x=0, y=delta)
E255 fails at (0, 0) <=> for all t: op_{-y0}(t, 0) != 0, where y0 <> 0 = 0 in the base.
"""
import sys, time
from pysat.solvers import Cadical153


def run(n, a, b, c, m):
    g = lambda x, y: (a * x + b * y + c) % n
    Linv = {}
    for y in range(n):
        for z in range(n):
            Linv[(y, g(y, z))] = z
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    op = [[[[new() for _ in range(m)] for _ in range(m)] for _ in range(m)] for _ in range(n)]  # op[d][s][t][v]
    S = Cadical153()
    for d in range(n):
        for s in range(m):
            for t in range(m):
                S.add_clause(op[d][s][t])
                for i in range(m):
                    for j in range(i + 1, m):
                        S.add_clause([-op[d][s][t][i], -op[d][s][t][j]])
            # left multiplication by (x,s) maps fibre over y bijectively: t -> op_d(s,t) bijective
            for v in range(m):
                S.add_clause([op[d][s][t][v] for t in range(m)])
    x = 0
    for delta in range(n):
        y = delta
        yx = g(y, x); u2 = g(yx, y)
        dA = (x - y) % n; dB = (y - yx) % n; dC = (u2 - x) % n; dD = (Linv[(y, x)] - y) % n
        for s in range(m):
            for t in range(m):
                U = [new() for _ in range(m)]; W = [new() for _ in range(m)]; Z = [new() for _ in range(m)]
                for u in range(m):
                    S.add_clause([-op[dA][t][s][u], U[u]])
                    for w in range(m):
                        S.add_clause([-U[u], -op[dB][u][t][w], W[w]])
                for w in range(m):
                    for z in range(m):
                        S.add_clause([-W[w], -op[dC][s][w][z], Z[z]])
                for z in range(m):
                    S.add_clause([-Z[z], op[dD][t][z][s]])
    y0 = [y for y in range(n) if g(y, 0) == 0]
    assert len(y0) == 1
    d0 = (0 - y0[0]) % n
    for t in range(m):
        S.add_clause([-op[d0][t][0][0]])
    t0 = time.time(); ok = S.solve(); dt = time.time() - t0
    T = None
    if ok:
        mod = set(l for l in S.get_model() if l > 0)
        O = [[[[v for v in range(m) if op[d][s][t][v] in mod][0] for t in range(m)] for s in range(m)] for d in range(n)]
        N = n * m
        T = [[g(X // m, Y // m) * m + O[(Y // m - X // m) % n][X % m][Y % m] for Y in range(N)] for X in range(N)]
    return ok, dt, T


def check(T):
    N = len(T)
    return (all(T[y][T[x][T[T[y][x]][y]]] == x for x in range(N) for y in range(N)),
            all(T[T[T[x][x]][x]][x] == x for x in range(N)))


if __name__ == "__main__":
    n, a, b, c = map(int, sys.argv[1:5])
    for m in map(int, sys.argv[5].split(",")):
        ok, dt, T = run(n, a, b, c, m)
        line = f"base Z{n} {a}x+{b}y+{c} |M|={m} (order {n*m}): {'SAT' if ok else 'unsat'} {dt:.1f}s"
        if ok:
            ch = check(T); line += f" check(677,255)={ch}"
            if ch[0] and not ch[1]:
                open("/tmp/m677/COUNTEREXAMPLE.txt", "a").write(f"{n} {a} {b} {c} {m}\n{T}\n")
                line += " *** COUNTEREXAMPLE ***"
        print(line, flush=True)
