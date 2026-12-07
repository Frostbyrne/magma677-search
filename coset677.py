"""Gamma-invariant magmas on coset spaces X = Gamma/H, searched for E677 & not E255.

x0 = H (base coset). x0 <> y := phi(y) with phi H-equivariant; x <> y := g_x phi(g_x^{-1} y)
where g_x is a fixed coset representative (g_x x0 = x). Well defined by equivariance.
E677 for all (x,y) <=> E677 for x = x0 (by invariance, transitivity).
E255 fails <=> no y with y <> x0 = x0 (ETP 677 lemma), and then fails everywhere by homogeneity.
"""
import sys, time
from pysat.solvers import Cadical153
from ti677 import cyclic, dihedral, symm, alt, metacyclic, product


def cosets(mul, H):
    n = len(mul)
    seen = {}
    reps = []
    for g in range(n):
        if g in seen: continue
        c = frozenset(mul[g][h] for h in H)
        for x in c: seen[x] = len(reps)
        reps.append(g)
    return reps, seen


def gen_subgroup(mul, gens):
    n = len(mul); e = [i for i in range(n) if all(mul[i][j] == j for j in range(n))][0]
    S = {e}; fr = [e]
    while fr:
        a = fr.pop()
        for g in gens:
            b = mul[a][g]
            if b not in S: S.add(b); fr.append(b)
    return sorted(S)


def search(mul, H, want_fail=True):
    n = len(mul)
    e = [i for i in range(n) if all(mul[i][j] == j for j in range(n))][0]
    inv = [[j for j in range(n) if mul[i][j] == e][0] for i in range(n)]
    reps, cos = cosets(mul, H)
    m = len(reps)
    act = [[cos[mul[g][reps[x]]] for x in range(m)] for g in range(n)]
    x0 = cos[e]
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    F = [[new() for _ in range(m)] for _ in range(m)]
    S = Cadical153()
    for a in range(m):
        S.add_clause(F[a])
        for i in range(m):
            for j in range(i + 1, m):
                S.add_clause([-F[a][i], -F[a][j]])
    for v in range(m):
        S.add_clause([F[a][v] for a in range(m)])
    for h in H:
        for a in range(m):
            for v in range(m):
                S.add_clause([-F[a][v], F[act[h][a]][act[h][v]]])
    ginv = [inv[g] for g in reps]
    def lit(x, z, w):
        gi = ginv[x]
        return F[act[gi][z]][act[gi][w]]
    for y in range(m):
        U = [new() for _ in range(m)]; W = [new() for _ in range(m)]; Z = [new() for _ in range(m)]
        for u in range(m):
            S.add_clause([-lit(y, x0, u), U[u]])
            for w in range(m):
                S.add_clause([-U[u], -lit(u, y, w), W[w]])
        for w in range(m):
            for z in range(m):
                S.add_clause([-W[w], -lit(x0, w, z), Z[z]])
        for z in range(m):
            S.add_clause([-Z[z], lit(y, z, x0)])
    if want_fail:
        for y in range(m):
            S.add_clause([-lit(y, x0, x0)])
    t0 = time.time()
    ok = S.solve()
    table = None
    if ok:
        mod = set(l for l in S.get_model() if l > 0)
        phi = [[v for v in range(m) if F[a][v] in mod][0] for a in range(m)]
        table = [[act[reps[x]][phi[act[ginv[x]][z]]] for z in range(m)] for x in range(m)]
    return ok, time.time() - t0, table, m


def check(T):
    N = len(T)
    return (all(T[y][T[x][T[T[y][x]][y]]] == x for x in range(N) for y in range(N)),
            all(T[T[T[x][x]][x]][x] == x for x in range(N)))


def groups():
    G = [("S4", symm(4)), ("A4", alt(4)), ("A5", alt(5)), ("S5", symm(5))]
    G += [(f"D{n}", dihedral(n)) for n in range(4, 25)]
    G += [("Z7:Z3", metacyclic(7, 3, 2)), ("Z13:Z3", metacyclic(13, 3, 3)), ("Z5:Z4", metacyclic(5, 4, 2)),
          ("Z11:Z5", metacyclic(11, 5, 3)), ("Z31:Z5", metacyclic(31, 5, 2)), ("Z19:Z9", metacyclic(19, 9, 4)),
          ("A4xZ5", product(alt(4), cyclic(5))), ("S3xZ7", product(dihedral(3), cyclic(7))),
          ("Z7:Z3xZ3", product(metacyclic(7, 3, 2), cyclic(3))), ("A4xZ7", product(alt(4), cyclic(7)))]
    return G


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    shard, nsh = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
    k = 0
    for name, mul in groups():
        n = len(mul)
        done = set()
        for g in range(n):
            H = gen_subgroup(mul, [g])
            if len(H) < 2 or tuple(H) in done: continue
            done.add(tuple(H))
            m = n // len(H)
            if m < lo or m > hi: continue
            k += 1
            if k % nsh != shard: continue
            ok, dt, T, m = search(mul, H)
            line = f"{name} |G|={n} H=<{g}> |H|={len(H)} |X|={m}: {'SAT' if ok else 'unsat'} {dt:.1f}s"
            if ok:
                c = check(T); line += f" check(677,255)={c}"
                if c[0] and not c[1]:
                    open("COUNTEREXAMPLE.txt", "a").write(f"{name} H={H}\n{T}\n")
                    line += "  *** COUNTEREXAMPLE ***"
            print(line, flush=True)
