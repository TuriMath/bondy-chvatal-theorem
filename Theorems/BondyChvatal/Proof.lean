import Theorems.BondyChvatal.A
import Theorems.BondyChvatal.B
import Theorems.BondyChvatal.Equiv

namespace TuriMath.BondyChvatal.Proof

open Classical

section Core

variable {n : ℕ} [NeZero n]

lemma one_val (hn : 3 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

lemma add_last (hn : 3 ≤ n) (p k : Fin n) (hk : k.val + 1 = n) : p + 1 + k = p := by
  apply Fin.ext
  have := one_val hn
  simp only [Fin.val_add_eq_ite, this]
  split_ifs <;> omega

lemma add_one_val (hn : 3 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 = n then 0 else i.val + 1 := by
  have := one_val hn
  simp only [Fin.val_add_eq_ite, this]
  split_ifs <;> omega

/-- The Ore rotation argument, in oriented form: if `G + uv` has a Hamiltonian cycle
`σ` which traverses `uv` as `u → v`, and `deg u + deg v ≥ n`, `u, v` nonadjacent, then `G`
has a Hamiltonian cycle. -/
lemma core (hn : 3 ≤ n) (G G' : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) (hdeg : n ≤ B.deg G v + B.deg G u)
    (hG' : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (σ : Equiv.Perm (Fin n)) (p : Fin n) (hu : σ p = u) (hv : σ (p + 1) = v)
    (hσ : ∀ i, G'.Adj (σ i) (σ (i + 1))) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, G.Adj (τ i) (τ (i + 1)) := by
  have h1 := one_val hn
  -- the Hamiltonian path `x 0 = v, …, x (n-1) = u`
  set x : Fin n → Fin n := fun k => σ (p + 1 + k) with hxdef
  have hxinj : Function.Injective x := fun a b h => by
    have := σ.injective h
    exact add_left_cancel this
  have hx0 : x 0 = v := by simp [hxdef, hv]
  have hxl : ∀ k : Fin n, k.val + 1 = n → x k = u := fun k hk => by
    simp only [hxdef, add_last hn p k hk, hu]
  have hlast : ∀ k : Fin n, x k = u → k.val + 1 = n := by
    intro k hk
    have hex : ∃ l : Fin n, l.val + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
    obtain ⟨l, hl⟩ := hex
    have := hxinj ((hxl l hl).trans hk.symm)
    rw [← this]; exact hl
  have hzero : ∀ k : Fin n, x k = v → k = 0 := fun k hk => hxinj (hk.trans hx0.symm)
  -- path edges
  have hpath : ∀ k : Fin n, k.val + 2 ≤ n → G.Adj (x k) (x (k + 1)) := by
    intro k hk
    have h := hσ (p + 1 + k)
    have e : x (k + 1) = σ (p + 1 + k + 1) := by simp [hxdef, add_assoc]
    rw [e]
    rcases (hG' _ _).1 h with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact h
    · exfalso
      have := hlast k h2; omega
    · exfalso
      have hk0 := hzero k h2
      have := hlast _ (e.trans h3)
      subst hk0
      rw [zero_add, h1] at this
      omega
  -- successor along the cycle
  set nxt : Fin n → Fin n := fun a => σ (σ.symm a + 1) with hnxt
  have hnxtinj : Function.Injective nxt := fun a b h => by
    have h2 := add_right_cancel (σ.injective h)
    exact σ.symm.injective h2
  have hnxtu : nxt u = v := by simp [hnxt, ← hu, hv]
  -- pigeonhole: some neighbour `a` of `u` has its successor adjacent to `v`
  obtain ⟨a, haN, hav⟩ : ∃ a, G.Adj u a ∧ G.Adj v (nxt a) := by
    let S1 := (Finset.univ.filter (G.Adj u)).image nxt
    let S2 := Finset.univ.filter (G.Adj v)
    have hS1 : S1.card = B.deg G u := by
      rw [Finset.card_image_of_injective _ hnxtinj]; rfl
    have hS2 : S2.card = B.deg G v := rfl
    have hsub1 : S1 ⊆ Finset.univ.erase v := by
      intro w hw
      simp only [S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨a, ha, rfl⟩ := hw
      rw [Finset.mem_erase]
      refine ⟨fun h => ?_, Finset.mem_univ _⟩
      have : a = u := hnxtinj (h.trans hnxtu.symm)
      subst this
      exact G.loopless.irrefl _ ha
    have hsub2 : S2 ⊆ Finset.univ.erase v := by
      intro w hw
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [Finset.mem_erase]
      refine ⟨fun h => ?_, Finset.mem_univ _⟩
      subst h
      exact G.loopless.irrefl _ hw
    have hcard : (Finset.univ.erase v).card < S1.card + S2.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        hS1, hS2]
      omega
    obtain ⟨w, hw⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hsub1 hsub2 hcard
    simp only [S1, S2, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw
    obtain ⟨⟨a, ha, rfl⟩, hw2⟩ := hw
    exact ⟨a, ha, hw2⟩
  -- position of `a` on the path
  set j : Fin n := σ.symm a - (p + 1) with hj
  have hxj : x j = a := by simp [hxdef, hj]
  have hxj1 : x (j + 1) = nxt a := by
    simp only [hxdef, hnxt, hj]
    congr 1
    rw [← add_assoc, add_sub_cancel]
  have hjn : j.val + 2 ≤ n := by
    have : ¬ j.val + 1 = n := fun h => by
      have := hxl j h
      rw [hxj] at this
      subst this
      exact G.loopless.irrefl _ haN
    have := j.isLt
    omega
  -- the new cycle: `x 0, …, x j, x (n-1), …, x (j+1)`
  let m : Fin n → Fin n := fun i =>
    if h : i.val ≤ j.val then i else ⟨n + j.val - i.val, by have := i.isLt; omega⟩
  have mval : ∀ i, (m i).val = if i.val ≤ j.val then i.val else n + j.val - i.val := by
    intro i; simp only [m]; split_ifs <;> rfl
  have hminj : Function.Injective m := by
    intro i i' h
    have := congrArg Fin.val h
    rw [mval, mval] at this
    have := i.isLt; have := i'.isLt
    apply Fin.ext
    split_ifs at * <;> omega
  let f : Fin n → Fin n := fun i => σ (p + 1 + m i)
  have hf : Function.Injective f := fun i i' h => hminj (add_left_cancel (σ.injective h))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i => ?_⟩
  show G.Adj (x (m i)) (x (m (i + 1)))
  have hi := i.isLt
  have hi1 := add_one_val hn i
  have h0 : (0 : Fin n).val = 0 := rfl
  by_cases hlt : i.val < j.val
  · have e1 : m i = i := Fin.ext (by rw [mval]; split_ifs <;> omega)
    have e2 : m (i + 1) = i + 1 := Fin.ext (by rw [mval]; split_ifs at * <;> omega)
    rw [e1, e2]
    exact hpath i (by omega)
  by_cases heq : i.val = j.val
  · have hij : i = j := Fin.ext heq
    have e1 : m i = i := Fin.ext (by rw [mval]; split_ifs <;> omega)
    have e2 : m (i + 1) = ⟨n - 1, by omega⟩ := Fin.ext (by rw [mval]; simp only; split_ifs at * <;> omega)
    rw [e1, e2, hij, hxj, hxl _ (by simp; omega)]
    exact haN.symm
  by_cases hl : i.val + 1 = n
  · have e1 : i + 1 = 0 := Fin.ext (by rw [hi1]; simp [hl])
    have hj1 := add_one_val hn j
    have e2 : m i = j + 1 := Fin.ext (by rw [mval, hj1]; split_ifs at * <;> omega)
    have e3 : m 0 = 0 := Fin.ext (by rw [mval]; split_ifs <;> omega)
    rw [e1, e2, e3, hxj1, hx0]
    exact hav.symm
  · set k : Fin n := ⟨n + j.val - i.val - 1, by omega⟩ with hk
    have hk1 := add_one_val hn k
    have e1 : m (i + 1) = k := Fin.ext (by rw [mval, hi1]; simp only [hk]; split_ifs at * <;> omega)
    have e2 : m i = k + 1 := Fin.ext (by rw [mval, hk1]; simp only [hk]; split_ifs at * <;> omega)
    rw [e1, e2]
    exact (hpath k (by simp only [hk]; omega)).symm

end Core

section Steps

lemma ham_iff_succ {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) :
    B.HamCycle G ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, G.Adj (σ i) (σ (i + 1)) := by
  unfold B.HamCycle
  simp only [finRotate_apply]

/-- One closure step does not destroy a Hamiltonian cycle's absence: if `G'` is obtained from
`G` by a closure step and `G'` is Hamiltonian, so is `G`. -/
lemma step_back {n : ℕ} (hn : 3 ≤ n) {G G' : SimpleGraph (Fin n)} (hs : B.ClosureStep G G')
    (h : B.HamCycle G') : B.HamCycle G := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u, v, huv, hnadj, hdeg, hadd⟩ := hs
  rw [ham_iff_succ] at h ⊢
  obtain ⟨σ, hσ⟩ := h
  have hG'' : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = v ∧ y = u) ∨ (x = u ∧ y = v) := fun x y => by
    rw [hadd]; tauto
  by_cases hex : ∃ p, (σ p = u ∧ σ (p + 1) = v) ∨ (σ p = v ∧ σ (p + 1) = u)
  · obtain ⟨p, hp | hp⟩ := hex
    · exact core hn G G' u v huv hnadj hdeg hadd σ p hp.1 hp.2 hσ
    · exact core hn G G' v u huv.symm (fun h => hnadj h.symm) (by omega) hG'' σ p hp.1 hp.2 hσ
  · refine ⟨σ, fun i => ?_⟩
    rcases (hadd _ _).1 (hσ i) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact absurd ⟨i, Or.inl ⟨h1, h2⟩⟩ hex
    · exact absurd ⟨i, Or.inr ⟨h1, h2⟩⟩ hex

lemma step_fwd {n : ℕ} {G G' : SimpleGraph (Fin n)} (hs : B.ClosureStep G G')
    (h : B.HamCycle G) : B.HamCycle G' := by
  obtain ⟨u, v, -, -, -, hadd⟩ := hs
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun i => (hadd _ _).2 (Or.inl (hσ i))⟩

end Steps

theorem mainB : B.Statement := by
  intro n hn G H k g h0 hg hk _
  subst h0 hk
  clear ‹B.NoMorePairs _›
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    have := ih (fun i hi => hg i (by omega))
    exact this.trans ⟨step_fwd (hg k (by omega)), step_back hn (hg k (by omega))⟩

end TuriMath.BondyChvatal.Proof

namespace TuriMath.BondyChvatal

/-- **Bondy–Chvátal theorem** (statement A). -/
theorem main : A.Statement := equiv.mpr Proof.mainB

end TuriMath.BondyChvatal
