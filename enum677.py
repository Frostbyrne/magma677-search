"""Enumerate all magmas of size n satisfying E677, up to isomorphism (SAT + blocking of orbits)."""
import sys, itertools, time
from pysat.solvers import Cadical153


def enum(n, cap=10**6):
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    V = [[[new() for _ in range(n)] for _ in range(n)] for _ in range(n)]  # V[x][y][v]: x<>y=v
    S = Cadical153()
    for x in range(n):
        for y in range(n):
            S.add_clause(V[x][y])
            for i in range(n):
                for j in range(i + 1, n):
                    S.add_clause([-V[x][y][i], -V[x][y][j]])
        # left multiplication L_x is a permutation
        for v in range(n):
            S.add_clause([V[x][y][v] for y in range(n)])
    # x = y<>(x<>((y<>x)<>y)) via aux
    for x in range(n):
        for y in range(n):
            U = [new() for _ in range(n)]; W = [new() for _ in range(n)]; Z = [new() for _ in range(n)]
            for u in range(n):
                S.add_clause([-V[y][x][u], U[u]])
                for w in range(n):
                    S.add_clause([-U[u], -V[u][y][w], W[w]])
            for w in range(n):
                for z in range(n):
                    S.add_clause([-W[w], -V[x][w][z], Z[z]])
            for z in range(n):
                S.add_clause([-Z[z], V[y][z][x]])
    perms = list(itertools.permutations(range(n)))
    found = []
    seen = set()
    while S.solve():
        mod = set(l for l in S.get_model() if l > 0)
        T = tuple(tuple([v for v in range(n) if V[x][y][v] in mod][0] for y in range(n)) for x in range(n))
        # block the whole isomorphism class
        orbit = set()
        for p in perms:
            pinv = [0] * n
            for i, pi in enumerate(p): pinv[pi] = i
            T2 = tuple(tuple(p[T[pinv[x]][pinv[y]]] for y in range(n)) for x in range(n))
            orbit.add(T2)
        for T2 in orbit:
            S.add_clause([-V[x][y][T2[x][y]] for x in range(n) for y in range(n)])
        found.append(T)
        if len(found) >= cap: break
    return found


if __name__ == "__main__":
    import json
    out = {}
    for n in range(1, int(sys.argv[1]) + 1):
        t0 = time.time()
        L = enum(n)
        e255 = [all(T[T[T[x][x]][x]][x] == x for x in range(n)) for T in L]
        print(f"n={n}: {len(L)} iso classes of 677 magmas, all satisfy 255: {all(e255)} ({time.time()-t0:.1f}s)", flush=True)
        out[n] = L
    json.dump(out, open("/home/frost/erdos-work/magmas677.json", "w"))
