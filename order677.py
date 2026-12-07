"""Exhaustive search for an order-n magma with E677 and not E255, split into orbit cases.

WLOG E255 fails at 0. Then R_0 (y -> y<>0) avoids 0 (ETP lemma: y<>x = x solvable <=> 255 at x).
Relabel the forward R_0-orbit of 0 as 0 -> 1 -> ... -> k -> s  (1 <= s <= k <= n-1).
Case (k,s): constraints 0<>0=1, 1<>0=2, ..., (k-1)<>0=k, k<>0=s, and y<>0 != 0 for all y.
Remaining labels k+1..n-1 are interchangeable: add lex-leader-lite symmetry breaking on column 0.
"""
import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.formula import CNF


def build(n, k, s, cube=()):
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    V = [[[new() for _ in range(n)] for _ in range(n)] for _ in range(n)]
    cls = []
    for x in range(n):
        for y in range(n):
            cls.append(V[x][y][:])
            for i in range(n):
                for j in range(i + 1, n):
                    cls.append([-V[x][y][i], -V[x][y][j]])
        for v in range(n):  # rows are permutations (L_x bijective)
            cls.append([V[x][y][v] for y in range(n)])
            for y1 in range(n):
                for y2 in range(y1 + 1, n):
                    cls.append([-V[x][y1][v], -V[x][y2][v]])
    for x in range(n):
        for y in range(n):
            U = [new() for _ in range(n)]; W = [new() for _ in range(n)]; Z = [new() for _ in range(n)]
            for u in range(n):
                cls.append([-V[y][x][u], U[u]])
                for w in range(n):
                    cls.append([-U[u], -V[u][y][w], W[w]])
            for w in range(n):
                for z in range(n):
                    cls.append([-W[w], -V[x][w][z], Z[z]])
            for z in range(n):
                cls.append([-Z[z], V[y][z][x]])
    for y in range(n):
        cls.append([-V[y][0][0]])
    for i in range(k):
        cls.append([V[i][0][i + 1]])
    cls.append([V[k][0][s]])
    # symmetry breaking among free labels F = k+1..n-1 (they are not in the orbit):
    # for y in F, y<>0 is not a free label larger than the smallest unused free label (value precedence on column 0)
    free = list(range(k + 1, n))
    for idx, y in enumerate(free):
        allowed_free = set(free[: idx + 1])  # y<>0 may introduce at most the next new free label
        for v in free:
            if v not in allowed_free:
                cls.append([-V[y][0][v]])
    for lit in cube:
        cls.append([lit])
    return cls, V, nv[0]


def solve_case(n, k, s, cube=()):
    cls, V, _ = build(n, k, s, cube)
    S = Cadical153(bootstrap_with=cls)
    t0 = time.time()
    ok = S.solve()
    T = None
    if ok:
        mod = set(l for l in S.get_model() if l > 0)
        T = [[[v for v in range(n) if V[x][y][v] in mod][0] for y in range(n)] for x in range(n)]
    return ok, time.time() - t0, T


if __name__ == "__main__":
    n = int(sys.argv[1])
    cases = [(k, s) for k in range(1, n) for s in range(1, k + 1)]
    if len(sys.argv) > 3:
        sh, nsh = int(sys.argv[2]), int(sys.argv[3]); cases = cases[sh::nsh]
    for k, s in cases:
        ok, dt, T = solve_case(n, k, s)
        print(f"n={n} k={k} s={s}: {'SAT' if ok else 'UNSAT'} {dt:.1f}s", flush=True)
        if ok:
            e677 = all(T[y][T[x][T[T[y][x]][y]]] == x for x in range(n) for y in range(n))
            e255 = all(T[T[T[x][x]][x]][x] == x for x in range(n))
            print("MODEL", e677, e255, T, flush=True)
