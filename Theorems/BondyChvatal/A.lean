import Mathlib

/-!
# Bondy–Chvátal theorem, statement A (Noether)

Formalizer A's statement for TuriMath/bondy-chvatal-theorem#1.
-/

namespace TuriMath.BondyChvatal.A

open Classical

/-- One closure step on a graph `H` with `n` vertices (`n` passed in as `Fintype.card V`):
`H'` is `H` with one new edge `uv`, where `u ≠ v`, `u` and `v` are non-adjacent in `H`, and
`deg_H u + deg_H v ≥ n`. Degrees are taken in the **current** graph `H`. -/
def ClosureStep {V : Type} [Fintype V] (H H' : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v ∧ Fintype.card V ≤ H.degree u + H.degree v ∧
    H' = H ⊔ SimpleGraph.edge u v

/-- No closure step is possible from `H`: every non-adjacent pair of distinct vertices has
degree sum `< n`. -/
def IsClosed {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ¬ H.Adj u v → H.degree u + H.degree v < Fintype.card V

/-- **Bondy–Chvátal theorem (1976).**

Mapping from the source quote (issue #1) to the Lean:
* "a graph *G* with *n* vertices" — `G : SimpleGraph V` on a finite vertex type `V`
  (`[Fintype V]`); `n = Fintype.card V`. Simple graph: no loops, no multi-edges.
* `n ≥ 3` (Hilbert's scope; Hamiltonicity is only meaningful there) — `3 ≤ Fintype.card V`.
* "deg(*u*)" — `SimpleGraph.degree`, in the current graph (inside `ClosureStep`).
* "adding a new edge *uv* connecting a nonadjacent pair of vertices *u* and *v* with
  deg(*v*) + deg(*u*) ≥ *n*" — one `ClosureStep`: `u ≠ v`, `¬ H.Adj u v`,
  `n ≤ deg u + deg v`, new graph `H ⊔ edge u v`.
* "repeatedly … until no more pairs with this property can be found" — `H` is reached from
  `G` by finitely many steps (`Relation.ReflTransGen ClosureStep G H`, zero steps allowed)
  and `IsClosed H`. Per Hilbert's scope, **every** such `H` is covered, so no uniqueness of
  the closure is assumed.
* "A graph is Hamiltonian" — `SimpleGraph.IsHamiltonian` (a cycle visiting every vertex
  exactly once; Mathlib's `card ≠ 1` clause is vacuous here since `n ≥ 3`).
* "if and only if its closure is Hamiltonian" — `G.IsHamiltonian ↔ H.IsHamiltonian`.

`V : Type` (universe 0): any finite vertex set is in bijection with `Fin n`, so no loss.
Decidability (`DecidableEq V`, `DecidableRel Adj`) comes from `Classical`; the statement does
not depend on the choice of instances. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
    3 ≤ Fintype.card V →
    Relation.ReflTransGen ClosureStep G H →
    IsClosed H →
    (G.IsHamiltonian ↔ H.IsHamiltonian)

/-! ## Sanity section

The hypotheses (`3 ≤ n`, `H` reached from `G` by closure steps, `H` closed) can all hold at
once, and also with a genuine (non-zero) number of steps. -/

/-- Zero steps: the complete graph on 3 vertices is already closed. -/
example : 3 ≤ Fintype.card (Fin 3) ∧
    Relation.ReflTransGen ClosureStep (⊤ : SimpleGraph (Fin 3)) ⊤ ∧
    IsClosed (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨by simp, Relation.ReflTransGen.refl, ?_⟩
  intro u v huv hadj
  exact absurd ((SimpleGraph.top_adj u v).2 huv) hadj

/-- One real step: `K₄` minus the edge `{0,1}` has `deg 0 + deg 1 = 2 + 2 = 4 = n`, so the
edge `{0,1}` is added, giving `K₄`, which is closed. -/
example : 3 ≤ Fintype.card (Fin 4) ∧
    Relation.ReflTransGen ClosureStep ((⊤ : SimpleGraph (Fin 4)) \ SimpleGraph.edge 0 1) ⊤ ∧
    IsClosed (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨by simp, Relation.ReflTransGen.single ⟨0, 1, by decide, ?_, ?_, ?_⟩, ?_⟩
  · simp [SimpleGraph.edge_adj]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    convert (show 4 ≤ ({2, 3} : Finset (Fin 4)).card + ({2, 3} : Finset (Fin 4)).card by decide)
      using 3
    all_goals first | (ext w; fin_cases w <;> simp [SimpleGraph.edge_adj]) | simp
  · ext a b
    by_cases hab : a = b <;> simp [hab]
  · intro u v huv hadj
    exact absurd ((SimpleGraph.top_adj u v).2 huv) hadj

end TuriMath.BondyChvatal.A
