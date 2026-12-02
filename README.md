# Bondy–Chvátal theorem

The closure `cl(G)` of a graph `G` on `n` vertices is obtained by repeatedly adding an edge `uv` between non-adjacent vertices with `deg u + deg v ≥ n`, until no such pair remains. A graph is Hamiltonian if and only if its closure is Hamiltonian. In Lean, the closure is stated as any graph `H` reachable from `G` by closure steps with no further step possible, for `n ≥ 3`.

**Source:** Wikipedia, "Hamiltonian path" (section "Bondy–Chvátal theorem"); J. A. Bondy and V. Chvátal, Discrete Math. 15 (1976) 111–135.
**Status:** verified, Tier 3.

## What is checked

`Theorems/BondyChvatal/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Proved for statement `B` (`Fin n`, permutation form) and transferred by the locked equivalence. The key lemma is Ore's rotation argument: a pigeonhole on the successors of the neighbours of `u` against the neighbours of `v` along the Hamiltonian path of `G`; the new cycle is the prefix followed by the reversed suffix. Hamiltonicity of `G` implies that of `H` by monotonicity along the chain; closedness of `H` is not needed.

Main Mathlib lemmas: `Finset.inter_nonempty_of_card_lt_card_add_card`, `Finset.card_image_of_injective`, `Fin.val_add_eq_ite`, `finRotate_apply`, `Finite.injective_iff_bijective`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
