"""Translation-invariant search for E677 & not E255 over finite groups.
x<>y := x * f(x^-1 y).  E677 <=> f(a * f(a^-1 * f(a) * f(f(a)^-1))) = a  for all a.
E255 fails (at every point, by invariance) iff  c*f(c^-1)*f((c*f(c^-1))^-1) != e, c = f(e).
"""
import sys, itertools, time
from pysat.solvers import Cadical153


def perm_group(gens):
    k = len(gens[0])
    e = tuple(range(k))
    elems = [e]; seen = {e}; i = 0
    while i < len(elems):
        a = elems[i]; i += 1
        for g in gens:
            b = tuple(g[a[j]] for j in range(k))
            if b not in seen:
                seen.add(b); elems.append(b)
    idx = {g: i for i, g in enumerate(elems)}
    n = len(elems)
    mul = [[idx[tuple(a[b[j]] for j in range(k))] for b in elems] for a in elems]
    return mul


def cyclic(n): return perm_group([tuple((i + 1) % n for i in range(n))])
def dihedral(n): return perm_group([tuple((i + 1) % n for i in range(n)), tuple((-i) % n for i in range(n))])
def symm(k): return perm_group([tuple([1, 0] + list(range(2, k))), tuple(list(range(1, k)) + [0])])
def alt(k):
    gens = [tuple([1, 2, 0] + list(range(3, k)))]
    if k > 3:
        gens.append(tuple(list(range(1, k)) + [0]) if k % 2 == 1 else tuple([0] + list(range(2, k)) + [1]))
    return perm_group(gens)
def product(A, B):
    na, nb = len(A), len(B)
    return [[A[i // nb][j // nb] * nb + B[i % nb][j % nb] for j in range(na * nb)] for i in range(na * nb)]
def metacyclic(p, q, r):  # Z_p x| Z_q with generator acting by x -> r x (r^q = 1 mod p)
    elems = [(a, b) for b in range(q) for a in range(p)]
    idx = {g: i for i, g in enumerate(elems)}
    def m(x, y):
        (a, b), (c, d) = x, y
        return ((a + pow(r, b, p) * c) % p, (b + d) % q)
    return [[idx[m(x, y)] for y in elems] for x in elems]


def search(mul, want_fail=True, limit=None):
    n = len(mul)
    e = [i for i in range(n) if all(mul[i][j] == j for j in range(n))][0]
    inv = [[j for j in range(n) if mul[i][j] == e][0] for i in range(n)]
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    F = [[new() for _ in range(n)] for _ in range(n)]   # F[a][v]: f(a)=v
    S = Cadical153()
    for a in range(n):
        S.add_clause(F[a])
        for i in range(n):
            for j in range(i + 1, n):
                S.add_clause([-F[a][i], -F[a][j]])
    # chain per a: b=f(a); c=f(b^-1); d=a^-1*b*c; g=f(d); f(a*g)=a   (O(n^3) via aux D[a][d])
    for a in range(n):
        D = [new() for _ in range(n)]
        for b in range(n):
            for c in range(n):
                S.add_clause([-F[a][b], -F[inv[b]][c], D[mul[mul[inv[a]][b]][c]]])
        for d in range(n):
            for g in range(n):
                S.add_clause([-D[d], -F[d][g], F[mul[a][g]][a]])
    # f is a permutation (L_e is bijective in a finite 677 magma)
    for v in range(n):
        S.add_clause([F[a][v] for a in range(n)])
    if want_fail:
        # by homogeneity, E255 fails  <=>  f has no fixed point
        for a in range(n):
            S.add_clause([-F[a][a]])
    t0 = time.time()
    ok = S.solve()
    f = None
    if ok:
        mod = set(l for l in S.get_model() if l > 0)
        f = [[v for v in range(n) if F[a][v] in mod][0] for a in range(n)]
    return ok, time.time() - t0, f


def verify(mul, f):
    n = len(mul)
    e = [i for i in range(n) if all(mul[i][j] == j for j in range(n))][0]
    inv = [[j for j in range(n) if mul[i][j] == e][0] for i in range(n)]
    op = [[mul[x][f[mul[inv[x]][y]]] for y in range(n)] for x in range(n)]
    e677 = all(op[y][op[x][op[op[y][x]][y]]] == x for x in range(n) for y in range(n))
    e255 = all(op[op[op[x][x]][x]][x] == x for x in range(n))
    return e677, e255, op


if __name__ == "__main__":
    groups = []
    for n in range(2, 64): groups.append((f"Z{n}", cyclic(n)))
    for n in range(3, 32): groups.append((f"D{n}", dihedral(n)))
    groups += [("S4", symm(4)), ("A4", alt(4)), ("A5", alt(5)), ("S5", symm(5))]
    for p in [3, 5, 7, 11, 13, 19, 31, 37, 43]:
        for q in range(2, p):
            if (p - 1) % q == 0:
                for r in range(2, p):
                    if pow(r, q, p) == 1 and all(pow(r, d, p) != 1 for d in range(1, q)):
                        groups.append((f"Z{p}:Z{q}", metacyclic(p, q, r))); break
    for a, b in [(2, 2), (2, 4), (3, 3), (2, 6), (4, 4), (2, 8), (3, 6), (5, 5), (2, 10), (3, 9), (7, 7), (2, 2 * 7)]:
        groups.append((f"Z{a}xZ{b}", product(cyclic(a), cyclic(b))))
    groups.append(("Z2^3", product(product(cyclic(2), cyclic(2)), cyclic(2))))
    groups.append(("Z2^4", product(product(cyclic(2), cyclic(2)), product(cyclic(2), cyclic(2)))))
    groups.append(("Z3^3", product(product(cyclic(3), cyclic(3)), cyclic(3))))
    groups.append(("A4xZ2", product(alt(4), cyclic(2))))
    groups.append(("S3xZ5", product(dihedral(3), cyclic(5))))
    groups.append(("A4xZ5", product(alt(4), cyclic(5))))
    for name, mul in groups:
        if len(mul) > 130: continue
        ok, dt, f = search(mul)
        tag = "SAT" if ok else "unsat"
        line = f"{name} (|G|={len(mul)}): {tag} {dt:.1f}s"
        if ok:
            e677, e255, op = verify(mul, f)
            line += f"  verify677={e677} 255holds={e255} f={f}"
        print(line, flush=True)
        if ok and e677 and not e255:
            print("COUNTEREXAMPLE", name, f, flush=True)
            open("/home/frost/erdos-work/COUNTEREXAMPLE.txt", "a").write(f"{name} {mul} {f}\n")
