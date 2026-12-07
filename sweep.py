"""Shardable translation-invariant sweep over non-cyclic groups, with a per-group time budget."""
import sys, time, threading
from pysat.solvers import Glucose4
import ti677
from ti677 import dihedral, metacyclic, product, cyclic, alt, symm, verify

def groups():
    G = []
    for n in range(5, 13): G.append((f"D{n}", dihedral(n)))           # orders 10..24
    G += [("A4", alt(4)), ("Z2xZ6", product(cyclic(2), cyclic(6))), ("Z2xZ2xZ3", product(product(cyclic(2), cyclic(2)), cyclic(3))),
          ("Z7:Z3", metacyclic(7, 3, 2)), ("Z13:Z3", metacyclic(13, 3, 3)), ("Z5:Z4", metacyclic(5, 4, 2)),
          ("Z3xZ3xZ2", product(product(cyclic(3), cyclic(3)), cyclic(2))), ("Z4xZ4", product(cyclic(4), cyclic(4))),
          ("Z2^4", product(product(cyclic(2), cyclic(2)), product(cyclic(2), cyclic(2)))), ("Z2xZ8", product(cyclic(2), cyclic(8))),
          ("S3xZ3", product(dihedral(3), cyclic(3))), ("Z3xZ6", product(cyclic(3), cyclic(6))), ("Q8xZ2?skip", None),
          ("S4", symm(4)), ("A4xZ2", product(alt(4), cyclic(2))), ("Z5xZ5", product(cyclic(5), cyclic(5)))]
    return [(a, b) for a, b in G if b is not None]

class Timed(Glucose4):
    pass

def run(shard, nshards, budget):
    # monkeypatch solver used by ti677.search to support interruption
    ti677.Cadical153 = lambda: Glucose4()
    for i, (name, mul) in enumerate(groups()):
        if i % nshards != shard: continue
        res = {}
        def work():
            res['r'] = ti677.search(mul)
        th = threading.Thread(target=work, daemon=True); th.start(); th.join(budget)
        if th.is_alive():
            print(f"{name} (|G|={len(mul)}): TIMEOUT after {budget}s", flush=True); continue
        ok, dt, f = res['r']
        line = f"{name} (|G|={len(mul)}): {'SAT' if ok else 'UNSAT'} {dt:.1f}s"
        if ok:
            e677, e255, op = verify(mul, f); line += f" verify677={e677} 255={e255} f={f}"
        print(line, flush=True)

if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
