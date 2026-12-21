import IsingInAField.CornerMinimumFamilies

open Matrix
open scoped BigOperators

namespace IsingInAField

/-- One bit changes in an update. The column factor accounts for the new
site and its interactions with unchanged bits, and u is the interaction
between the old and the new bit. -/
def cornerPointUpdate {K : Type*} [CommRing K] (j : ℕ) (u : K)
    (columnFactor : Finset ℕ → K) (S T : Finset ℕ) : K :=
  if S.erase j = T.erase j then columnFactor T * (if j ∈ S ∧ j ∈ T then u else 1) else 0

@[simp] theorem cornerPointUpdate_eq_zero_of_erase_ne {K : Type*} [CommRing K]
    {j : ℕ} {u : K} {f : Finset ℕ → K} {S T : Finset ℕ} (h : S.erase j ≠ T.erase j) :
    cornerPointUpdate j u f S T = 0 := by simp [cornerPointUpdate, h]

private theorem exists_perm_of_nonzero_det_unmodified {n K : Type*}
    [Fintype n] [DecidableEq n] [CommRing K] {j : ℕ}
    {p q : n → Finset ℕ} (M : Matrix n n K)
    (hzero : ∀ i l, (p i).erase j ≠ (q l).erase j → M i l = 0)
    (hM : M.det ≠ 0) :
    ∃ σ : Equiv.Perm n, ∀ i, (p (σ i)).erase j = (q i).erase j := by
  classical
  by_contra! h
  apply hM
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := h σ
  rw [Finset.prod_eq_zero (f := fun k => M (σ k) k) (Finset.mem_univ i) (hzero _ _ hi), smul_zero]

/-- A determinant-preserving correspondence preserves the cardinality
of every fiber determined by the unchanged bits. -/
theorem cornerUpdate_fiber_card_eq_of_det_ne_zero {n K : Type*}
    [Fintype n] [DecidableEq n] [CommRing K] {j : ℕ}
    (p q : n ↪ Finset ℕ) (M : Matrix n n K)
    (hzero : ∀ i l, (p i).erase j ≠ (q l).erase j → M i l = 0) (hM : M.det ≠ 0)
    (S : Finset ℕ) :
    ((Finset.univ.map p).filter fun T => T.erase j = S).card =
      ((Finset.univ.map q).filter fun T => T.erase j = S).card := by
  classical
  obtain ⟨σ,hσ⟩ := exists_perm_of_nonzero_det_unmodified M hzero hM
  rw [Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  rw [← Equiv.sum_comp (σ : n ≃ n) (fun i : n => if (p i).erase j = S then (1 : ℕ) else 0)]
  simp_rw [hσ]

private theorem eq_or_eq_erase_of_same_fiber {S T : Finset ℕ} {j : ℕ}
    (hS : j ∈ S) (h : T.erase j = S.erase j) : T = S ∨ T = S.erase j := by
  by_cases hT : j ∈ T
  · exact Or.inl (by rw [← Finset.insert_erase hT, h, Finset.insert_erase hS])
  · exact Or.inr (by simpa [Finset.erase_eq_of_not_mem hT] using h)

private theorem subset_of_aligned_downward_closed {n : Type*} [Fintype n]
    (p q : n ↪ Finset ℕ) {j : ℕ}
    (hp : CornerFamilyDownwardClosed (Finset.univ.map p))
    (hq : CornerFamilyDownwardClosed (Finset.univ.map q))
    (he : ∀ i, (p i).erase j = (q i).erase j) :
    Finset.univ.map p ⊆ Finset.univ.map q := by
  intro S hS
  obtain ⟨i,_,ri⟩ := Finset.mem_map.mp hS
  subst S
  have hqmem (l : n) : q l ∈ Finset.univ.map q := Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩
  by_cases hi : j ∈ p i
  · have hpe : (p i).erase j ∈ Finset.univ.map p := hp hS (Finset.erase_subset _ _)
    obtain ⟨l,_,hl⟩ := Finset.mem_map.mp hpe
    have hne : q l ≠ q i := by
      intro he'
      have hli := q.injective he'
      subst l
      have hh : j ∈ (p i).erase j := hl ▸ hi
      exact (Finset.not_mem_erase _ _) hh
    have h₁ := eq_or_eq_erase_of_same_fiber hi (he i).symm
    have h₂ := eq_or_eq_erase_of_same_fiber hi (by rw [← he l, hl, Finset.erase_idem])
    rcases h₁ with h₁ | h₁
    · exact h₁ ▸ hqmem i
    · rcases h₂ with h₂ | h₂
      · exact h₂ ▸ hqmem l
      · exact (hne (h₂.trans h₁.symm)).elim
  · have hh : (q i).erase j = p i := by simpa [Finset.erase_eq_of_not_mem hi] using (he i).symm
    exact hh ▸ hq (hqmem i) (Finset.erase_subset _ _)

private theorem map_univ_perm {n τ : Type*} [Fintype n] (p : n ↪ τ) (σ : Equiv.Perm n) :
    Finset.univ.map (σ.toEmbedding.trans p) = Finset.univ.map p := by
  ext v
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i,hi⟩ => ⟨σ i,hi⟩, fun ⟨i,hi⟩ => ⟨σ.symm i,by simpa using hi⟩⟩

/-- An update with a nonzero determinant cannot change a minimizing
family. Equal-weight ties do not require any ordering or tie-breaking. -/
theorem cornerUpdate_minimum_families_eq {n K : Type*}
    [Fintype n] [DecidableEq n] [CommRing K] {N j : ℕ}
    (p q : n ↪ Finset ℕ) (M : Matrix n n K)
    (hp : IsMinimumCornerFamily N (Finset.univ.map p))
    (hq : IsMinimumCornerFamily N (Finset.univ.map q))
    (hzero : ∀ i l, (p i).erase j ≠ (q l).erase j → M i l = 0)
    (hM : M.det ≠ 0) : Finset.univ.map p = Finset.univ.map q := by
  obtain ⟨σ,hσ⟩ := exists_perm_of_nonzero_det_unmodified M hzero hM
  let p' := σ.toEmbedding.trans p
  have hrelabel : Finset.univ.map p' = Finset.univ.map p := map_univ_perm p σ
  have hp' : CornerFamilyDownwardClosed (Finset.univ.map p') := hrelabel.symm ▸ hp.downwardClosed
  have hq' := hq.downwardClosed
  rw [← hrelabel]
  exact Finset.Subset.antisymm (subset_of_aligned_downward_closed p' q hp' hq' hσ)
    (subset_of_aligned_downward_closed q p' hq' hp' (fun i => (hσ i).symm))

/-- A physical two-string block after removing the column factors. -/
def cornerUpdateTwoBitBlock {K : Type*} [CommRing K] (u : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => if i = 1 ∧ j = 1 then u else 1

theorem det_cornerUpdateTwoBitBlock {K : Type*} [CommRing K] (u : K) :
    (cornerUpdateTwoBitBlock u).det = u - 1 := by
  rw [Matrix.det_fin_two]
  simp [cornerUpdateTwoBitBlock]

end IsingInAField
