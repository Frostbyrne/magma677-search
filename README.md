# magma677-search: structured searches for a finite countermodel to E677 ⇒ E255

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25011756.svg)](https://doi.org/10.5281/zenodo.25011756)

The **last open implication** of the [Equational Theories Project](https://github.com/teorth/equational_theories)
(ETP Problem 8.1) asks whether every finite magma satisfying

    E677:  x = y ◇ (x ◇ ((y ◇ x) ◇ y))

also satisfies `E255: x = ((x ◇ x) ◇ x) ◇ x`. The ETP conjectures the answer is *no*, i.e. that a
finite countermodel exists. This repository records structured SAT searches for such a countermodel.
**None was found.** Everything below is negative evidence, not a resolution.

## Families searched

1. **Translation-invariant models over groups**: `x ◇ y = x · f(x⁻¹y)` (`ti677.py`).
   E677 is equivalent to the one-variable equation `f(a · f(a⁻¹ · f(a) · f(f(a)⁻¹))) = a`.
   `f = L_e` is a permutation. By homogeneity, **E255 fails iff `f` is fixed-point-free**: `y ◇ e = e`
   iff `f(y⁻¹) = y⁻¹`. A countermodel in this family is therefore a derangement solving the equation.
   *Result:* UNSAT, so there is no countermodel, for every cyclic group `Z_n` with `n ≤ 14`.
   The encoding was sanity-checked: it recovers the known models on `Z_5` and `Z_11`, and finds none
   on `Z_7`.
   *Also UNSAT (Actions run 47773043643):* dihedral groups D5, D6, D7, D8 (orders 10–16).
3. **Γ-invariant magmas on coset spaces** `X = Γ/H` (`coset677.py`): `x0 ◇ y = φ(y)` with `φ`
   `H`-equivariant and `x ◇ y = g_x φ(g_x⁻¹ y)`. This generalizes family 1 (which is `H = 1`).
   If `H` fixes only `x0`, the model is idempotent, so E255 holds. *Result:* 161 instances, all UNSAT,
   with `|X|` between 11 and 40, over S4, A4, A5, S5 and D4–D16 with cyclic subgroups `H`
   (`results_coset_11_40.txt`). The run was stopped at a hard D16 instance.
4. **Nonlinear extensions** `G × M`, with `(x,s) ◇ (y,t) = (x ◇ y, op_{x,y}(s,t))`, of a linear
   677-magma `G` that satisfies 255, with arbitrary fibre operations `op_{x,y}` (`ext677.py`).
   *Remark:* if a 677-magma has a congruence, left multiplications permute the classes, so the
   classes all have equal size. A countermodel with a quotient `G` is then exactly such an extension.
   *Result:* UNSAT for `G = Z_7` (`4x+3y+c` and `4x+y+c`; all values of `c` are isomorphic) with
   `|M| ≤ 3`, and also `|M| = 4` for `4x+3y+c`. Also UNSAT for `Z_13 (9x+11y+1)` with `|M| ≤ 3`
   (and `|M| = 4` at one base point), and for `Z_19` bases with `|M| ≤ 3–4`. Idempotent bases such as
   `F_5 (2x−y)` cannot help: the critical fibre operation sits on the diagonal and would itself have
   to be a smaller countermodel.

These complement the exhaustive order-10 exclusion reported in teorth/equational_theories#1464.

5. **Translation-invariant extensions of the non-idempotent F31 model** `x ◇ y = 5x − 4y + c` (`tiext677.py`).
   This is the only translation-invariant linear 677 model without idempotents (ETP blueprint ch. 13).
   It is a natural base because the critical fibre operation sits off the diagonal. The fibre operations
   `op_{y−x}` depend only on the difference, so there are 31 operations in total.
   *Result:* UNSAT for `|M| = 2, 3` (orders 62 and 93). `|M| = 4` (order 124) did not finish in 25 minutes.
   *Validation:* with every fibre operation fixed to the `Z_5` model `2s − t`, the solver accepts the
   order-155 product model, which checks as 677 ∧ 255, and rejects it once 255-failure is required.

## Reproduce

```sh
python -m venv venv && venv/bin/pip install python-sat
venv/bin/python ti677.py            # translation-invariant sweep
venv/bin/python ext677.py 7 4 3 1 2,3,4
```

Linear 677 models over `Z_n` (`n < 64`) are listed by `bases677b.py`.
