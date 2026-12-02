import Mathlib

/-!
# Bondy–Chvátal theorem, statement B (Gauss, blind to A)

Source (TuriMath/bondy-chvatal-theorem#1, quoting Wikipedia "Hamiltonian path", section
"Bondy–Chvátal theorem"; Bondy and Chvátal, Discrete Math. 15 (1976)):

> The Bondy–Chvátal theorem operates on the closure cl(G) of a graph G with n vertices, obtained by
> repeatedly adding a new edge uv connecting a nonadjacent pair of vertices u and v with
> deg(v) + deg(u) ≥ n until no more pairs with this property can be found.
>
> Bondy–Chvátal Theorem (1976). A graph is Hamiltonian if and only if its closure is Hamiltonian.

This file uses the most elementary phrasing it can: vertices are `Fin n`, a degree is a count of
neighbours, an added edge is spelled out as an adjacency rule, and a Hamiltonian cycle is a cyclic
ordering `σ 0, σ 1, …, σ (n-1), σ 0` of all the vertices in which consecutive ones are adjacent.

Mapping, one line per part of the source:
* "a graph G with n vertices"            ↦ `G : SimpleGraph (Fin n)` (finite simple graph, vertex set `Fin n`)
* (issue scope: n ≥ 3)                     ↦ `3 ≤ n`
* "deg(u)"                                 ↦ `deg G u`, the number of `w` with `G.Adj u w`
* "adding a new edge uv"                   ↦ `AddEdge G u v G'`: `G'` has exactly the edges of `G` plus `uv`
* "a nonadjacent pair of vertices u and v" ↦ `u ≠ v ∧ ¬ G.Adj u v`
* "deg(v) + deg(u) ≥ n"                    ↦ `n ≤ deg G v + deg G u`, degrees in the CURRENT graph (issue scope)
* "repeatedly adding …"                    ↦ a finite chain `g 0 = G, g 1, …, g k = H` with `ClosureStep (g i) (g (i+1))`
* "until no more pairs … can be found"     ↦ `NoMorePairs H`
* "its closure"                            ↦ ANY such `H`; uniqueness of cl(G) is not assumed (issue scope)
* "Hamiltonian"                            ↦ `HamCycle`: a cycle visiting every vertex exactly once
* "if and only if"                         ↦ `HamCycle G ↔ HamCycle H`
-/

namespace TuriMath.BondyChvatal.B

open Classical in
/-- `deg G v`: the number of neighbours of `v` in `G`. -/
noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w).card

/-- `G'` is `G` with the single edge `uv` added (and nothing else changed). -/
def AddEdge {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (G' : SimpleGraph (Fin n)) : Prop :=
  ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- One step of the closure process: pick distinct nonadjacent `u, v` whose degrees in the current
graph `G` sum to at least `n`, and add the edge `uv`. -/
def ClosureStep {n : ℕ} (G G' : SimpleGraph (Fin n)) : Prop :=
  ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ n ≤ deg G v + deg G u ∧ AddEdge G u v G'

/-- No pair is left for the closure process: every distinct nonadjacent pair has degree sum `< n`. -/
def NoMorePairs {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, u ≠ v → ¬ H.Adj u v → deg H v + deg H u < n

/-- `G` is Hamiltonian: the vertices can be listed in a cyclic order `σ 0, σ 1, …, σ (n-1)`
(each vertex once, `σ` a permutation) with `σ i` adjacent to the next one, `σ (n-1)` to `σ 0`.
For `n ≥ 3` this is exactly a cycle through every vertex once. -/
def HamCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, G.Adj (σ i) (σ (finRotate n i))

/-- **Bondy–Chvátal (1976).** For a graph `G` on `n ≥ 3` vertices and any graph `H` reached from `G`
by finitely many closure steps after which no pair is left, `G` is Hamiltonian iff `H` is. -/
def Statement : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G H : SimpleGraph (Fin n)) (k : ℕ) (g : ℕ → SimpleGraph (Fin n)),
    g 0 = G → (∀ i < k, ClosureStep (g i) (g (i + 1))) → g k = H → NoMorePairs H →
    (HamCycle G ↔ HamCycle H)

/-! ## Sanity section: the hypotheses can all hold at once, and small cases come out right -/

section Sanity

/-- `K4` minus the edge `01`. -/
def K4m : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ x.val + y.val ≠ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- In any graph on `Fin m` with decidable adjacency, `deg` is the computable count. -/
lemma deg_eq {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (v : Fin m) :
    deg G v = (Finset.univ.filter fun w => G.Adj v w).card := by
  unfold deg; congr 1; ext w; simp

instance : DecidableRel K4m.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- For n = 4: in `K4` minus `01`, deg 0 = deg 1 = 2, and 2 + 2 ≥ 4, so a closure step adds `01`
and gives `K4`. -/
lemma step_K4m : ClosureStep K4m (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨0, 1, by decide, by decide, ?_, ?_⟩
  · rw [deg_eq, deg_eq]; decide
  · intro x y; simp only [SimpleGraph.top_adj, K4m]; revert x y; decide

/-- `K4` has no nonadjacent distinct pair, so the process stops there. -/
lemma noMore_K4 : NoMorePairs (⊤ : SimpleGraph (Fin 4)) := by
  intro u v huv h; exact absurd ((SimpleGraph.top_adj u v).2 huv) h

/-- The full hypothesis set of `Statement` holds at once for n = 4, G = K4 − 01, H = K4, k = 1. -/
example : ∃ (g : ℕ → SimpleGraph (Fin 4)), g 0 = K4m ∧
    (∀ i < 1, ClosureStep (g i) (g (i + 1))) ∧ g 1 = ⊤ ∧ NoMorePairs (g 1) := by
  refine ⟨fun i => if i = 0 then K4m else ⊤, rfl, ?_, rfl, noMore_K4⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact step_K4m

/-- n = 3: the triangle `K3` is Hamiltonian (0 → 1 → 2 → 0). -/
example : HamCycle (⊤ : SimpleGraph (Fin 3)) :=
  ⟨1, by decide⟩

/-- n = 4: `K4 − 01` is Hamiltonian too (0 → 2 → 1 → 3 → 0), as the theorem predicts from `K4`. -/
example : HamCycle K4m :=
  ⟨Equiv.swap 1 2, by decide⟩

/-- n = 3: the empty graph is not Hamiltonian. -/
example : ¬ HamCycle (⊥ : SimpleGraph (Fin 3)) := by
  rintro ⟨σ, h⟩; exact h 0

/-- n = 3: the empty graph is already closed (all degrees 0, 0 + 0 < 3), so for k = 0 the theorem
says ⊥ is Hamiltonian iff ⊥ is: trivially consistent. -/
example : NoMorePairs (⊥ : SimpleGraph (Fin 3)) := by
  intro u v _ _; rw [deg_eq, deg_eq]; revert u v; decide

/-- n = 4: the path 0–1–2–3 has degrees 1,2,2,1, every nonadjacent pair sums to ≤ 3 < 4, so it is
its own closure; it is not Hamiltonian (vertex 0 has only one neighbour). -/
def P4 : SimpleGraph (Fin 4) where
  Adj x y := x.val + 1 = y.val ∨ y.val + 1 = x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by omega⟩

instance : DecidableRel P4.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

example : NoMorePairs P4 := by
  intro u v; rw [deg_eq, deg_eq]; revert u v; decide

example : ¬ HamCycle P4 := by
  rintro ⟨σ, h⟩
  -- vertex 0 = σ j appears with two different neighbours σ (j-1) and σ (j+1) on the cycle
  revert σ; decide

end Sanity

end TuriMath.BondyChvatal.B
