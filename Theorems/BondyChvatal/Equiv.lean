import Theorems.BondyChvatal.A
import Theorems.BondyChvatal.B

namespace TuriMath.BondyChvatal.Equiv

open Classical

/-! ## Hamiltonicity: `IsHamiltonian` vs the permutation form -/

lemma rot_sub (m : ℕ) (i : Fin (m + 2)) : finRotate (m + 2) i - i = 1 := by
  rcases Nat.lt_or_ge i.val (m + 1) with h | h
  · have := finRotate_of_lt (n := m + 1) (k := i.val) h
    rw [show i = ⟨i.val, i.2⟩ from rfl, this]
    ext; simp [Fin.sub_def]
    rw [show m + 1 + 1 - i.val + (i.val + 1) = (m + 2) + 1 by omega, Nat.add_mod_left]
    simp
  · have hi : i = Fin.last (m + 1) := by ext; simp; omega
    subst hi
    have := finRotate_last' (n := m + 1)
    rw [show (Fin.last (m + 1)) = ⟨m + 1, by omega⟩ from rfl, this]
    ext; simp [Fin.val_neg']

lemma rot_adj (m : ℕ) (i : Fin (m + 2)) :
    (SimpleGraph.cycleGraph (m + 2)).Adj i (finRotate (m + 2) i) :=
  SimpleGraph.cycleGraph_adj.2 (Or.inr (rot_sub m i))

lemma ham_iff {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) :
    G.IsHamiltonian ↔ B.HamCycle G := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simpa using hn)]
  rw [Fintype.card_fin]
  constructor
  · rintro ⟨f⟩
    refine ⟨Equiv.ofBijective f.toHom (Finite.injective_iff_bijective.mp f.injective), fun i => ?_⟩
    exact f.toHom.map_adj (rot_adj m i)
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨⟨σ, fun {a b} h => ?_⟩, σ.injective⟩⟩
    have key : ∀ x y : Fin (m + 2), y - x = 1 → y = finRotate (m + 2) x := fun x y hxy =>
      sub_left_injective (hxy.trans (rot_sub m x).symm)
    rw [SimpleGraph.cycleGraph_adj] at h
    rcases h with h | h
    · have := key b a h
      rw [this]; exact (hσ b).symm
    · rw [key a b h]; exact hσ a

/-! ## Closure steps on `Fin n`: A-style versus B-style -/

lemma deg_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : B.deg G v = G.degree v := by
  unfold B.deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp

lemma step_iff {n : ℕ} (G G' : SimpleGraph (Fin n)) :
    A.ClosureStep G G' ↔ B.ClosureStep G G' := by
  unfold A.ClosureStep B.ClosureStep B.AddEdge
  simp only [Fintype.card_fin, deg_eq]
  constructor
  · rintro ⟨u, v, h1, h2, h3, rfl⟩
    refine ⟨u, v, h1, h2, by omega, fun x y => ?_⟩
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (h | ⟨h | h, _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h, by rw [h.1, h.2]; exact h1⟩
      · exact Or.inr ⟨Or.inr h, by rw [h.1, h.2]; exact h1.symm⟩
  · rintro ⟨u, v, h1, h2, h3, h4⟩
    refine ⟨u, v, h1, h2, by omega, ?_⟩
    ext x y
    rw [h4 x y]
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h, by rw [h.1, h.2]; exact h1⟩
      · exact Or.inr ⟨Or.inr h, by rw [h.1, h.2]; exact h1.symm⟩
    · rintro (h | ⟨h | h, _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

lemma closed_iff {n : ℕ} (H : SimpleGraph (Fin n)) : A.IsClosed H ↔ B.NoMorePairs H := by
  unfold A.IsClosed B.NoMorePairs
  simp only [Fintype.card_fin, deg_eq]
  refine forall_congr' fun u => forall_congr' fun v => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [add_comm]

lemma chain_iff {n : ℕ} (G H : SimpleGraph (Fin n)) :
    Relation.ReflTransGen A.ClosureStep G H ↔
      ∃ (k : ℕ) (g : ℕ → SimpleGraph (Fin n)),
        g 0 = G ∧ (∀ i < k, B.ClosureStep (g i) (g (i + 1))) ∧ g k = H := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => G, rfl, by simp, rfl⟩
    | @tail b c _ hs ih =>
      obtain ⟨k, g, h0, hg, hk⟩ := ih
      refine ⟨k + 1, fun i => if i ≤ k then g i else c, by simpa using h0, ?_, by simp⟩
      intro i hi
      by_cases hik : i < k
      · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, ite_true]; exact hg i hik
      · have : i = k := by omega
        subst this
        simp only [le_refl, ite_true, show ¬ (i + 1 ≤ i) by omega, ite_false]
        rw [hk]; exact (step_iff _ _).1 hs
  · rintro ⟨k, g, h0, hg, hk⟩
    subst h0 hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      exact (ih fun i hi => hg i (by omega)).tail ((step_iff _ _).2 (hg k (by omega)))

/-! ## Transport along a bijection of vertex types -/

section Transport

variable {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W)

omit [Fintype V] [Fintype W] in
lemma degree_comap (H : SimpleGraph V) (u : V) [Fintype ((H.comap e.symm).neighborSet (e u))]
    [Fintype (H.neighborSet u)] :
    (H.comap e.symm).degree (e u) = H.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_nbij' e.symm e ?_ ?_ ?_ ?_
  · intro y hy; simpa using hy
  · intro y hy; simpa using hy
  · intro y _; simp
  · intro y _; simp

lemma step_comap {H H' : SimpleGraph V} (h : A.ClosureStep H H') :
    A.ClosureStep (H.comap e.symm) (H'.comap e.symm) := by
  obtain ⟨u, v, h1, h2, h3, rfl⟩ := h
  refine ⟨e u, e v, by simpa using h1, by simpa using h2, ?_, ?_⟩
  · rw [degree_comap, degree_comap]; rwa [← Fintype.card_congr e]
  · ext x y
    simp only [SimpleGraph.comap_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      Equiv.symm_apply_eq]
    simp

lemma rtg_comap {G H : SimpleGraph V} (hr : Relation.ReflTransGen A.ClosureStep G H) :
    Relation.ReflTransGen A.ClosureStep (G.comap e.symm) (H.comap e.symm) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (step_comap e hs)

lemma closed_comap {H : SimpleGraph V} (h : A.IsClosed H) : A.IsClosed (H.comap e.symm) := by
  intro x y hxy hadj
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  rw [degree_comap, degree_comap, ← Fintype.card_congr e]
  exact h _ _ (by simpa using hxy) (by simpa using hadj)

lemma ham_comap (hV : 3 ≤ Fintype.card V) (H : SimpleGraph V) :
    (H.comap e.symm).IsHamiltonian ↔ H.IsHamiltonian := by
  have hc : Fintype.card W = Fintype.card V := (Fintype.card_congr e).symm
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by omega),
    SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hV, hc]
  exact SimpleGraph.isContained_congr_right (SimpleGraph.Iso.comap e.symm H)

end Transport

end TuriMath.BondyChvatal.Equiv

namespace TuriMath.BondyChvatal

open Classical _root_.TuriMath.BondyChvatal.Equiv in
/-- The two statements (A, B) are equivalent. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · -- A → B: specialise A to `V = Fin n`, translate hypotheses and conclusion.
    intro hA n hn G H k g h0 hg hk hno
    have hr : Relation.ReflTransGen A.ClosureStep G H :=
      (chain_iff G H).2 ⟨k, g, h0, hg, hk⟩
    have := hA (Fin n) G H (by simpa using hn) hr ((closed_iff H).2 hno)
    rw [← ham_iff hn, ← ham_iff hn]; convert this
  · -- B → A: transport along `V ≃ Fin (card V)` and use B on `Fin (card V)`.
    intro hB V _ G H hn hr hc
    set e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hr' : Relation.ReflTransGen A.ClosureStep (G.comap e.symm) (H.comap e.symm) :=
      rtg_comap e hr
    obtain ⟨k, g, h0, hg, hk⟩ := (chain_iff _ _).1 hr'
    have := hB _ hn _ _ k g h0 hg hk ((closed_iff _).1 (closed_comap e hc))
    rw [← ham_iff hn, ← ham_iff hn] at this
    rw [← ham_comap e hn G, ← ham_comap e hn H]
    convert this

end TuriMath.BondyChvatal
