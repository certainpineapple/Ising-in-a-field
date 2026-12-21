import IsingInAField.CornerPointUpdate

open Matrix
open scoped BigOperators

namespace IsingInAField

private theorem det_eq_prod_of_strict_offDiag {n K : Type*}
    [Fintype n] [DecidableEq n] [CommRing K]
    (M : Matrix n n K) (grade : n → ℕ)
    (h : ∀ i j, M i j ≠ 0 → i ≠ j → grade j < grade i) :
    M.det = ∏ i, M i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (Equiv.refl n)]
  · simp
  · intro σ _ hσ
    by_contra! hn
    have hentry (i : n) : M (σ i) i ≠ 0 := by
      intro hz
      exact hn (by rw [Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ i) hz, smul_zero])
    have hge (i : n) : grade i ≤ grade (σ i) := by
      by_cases he : σ i = i
      · rw [he]
      · exact (h _ _ (hentry i) he).le
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      apply Classical.byContradiction
      intro ha
      exact hσ (Equiv.ext (fun x => Classical.not_not.mp (not_exists.mp ha x)))
    have hh : (∑ i, grade i) < ∑ i, grade (σ i) :=
      Finset.sum_lt_sum (fun i _ => hge i) ⟨i,Finset.mem_univ _,h _ _ (hentry i) hi⟩
    exact hh.ne (Fintype.sum_equiv σ.symm _ _ (fun i => by simp))
  · simp

private theorem erase_eq_of_mem_same {j : ℕ} {S T : Finset ℕ} (h : S.erase j = T.erase j)
    (hj : j ∈ S ↔ j ∈ T) : S = T := by
  ext i
  by_cases hi : i = j
  · simpa [hi] using hj
  · simpa [Finset.mem_erase, hi] using (show i ∈ S.erase j ↔ i ∈ T.erase j by rw [h])

/-- The determinant on a downward-closed family has one factor u−1 for
each occupied member. Unoccupied members contribute their column factor. -/
theorem det_cornerPointUpdate_downwardClosed {K : Type*} [CommRing K]
    (j : ℕ) (u : K) (f : Finset ℕ → K) (F : Finset (Finset ℕ))
    (hF : CornerFamilyDownwardClosed F) :
    (Matrix.of fun S T : F => cornerPointUpdate j u f S T).det =
      ∏ S : F, f S * (if j ∈ S.val then u-1 else 1) := by
  classical
  let L : Matrix F F K := Matrix.of fun S T => if T.val = S.val.erase j then 1
    else if T = S then 1 else 0
  let D : Matrix F F K := diagonal fun S : F => if j ∈ S.val then u-1 else 1
  have hL : L.det = 1 := by
    rw [det_eq_prod_of_strict_offDiag L (fun S : F => S.val.card)]
    · simp [L]
    · intro S T hne hdiff
      have he : T.val = S.val.erase j := by
        by_contra h
        exact hne (by simp [L,h,Ne.symm hdiff])
      have hj : j ∈ S.val := by
        by_contra h
        have hEq : T.val = S.val := he.trans (Finset.erase_eq_of_not_mem h)
        exact hdiff (Subtype.ext hEq.symm)
      rw [he]
      exact Finset.card_lt_card (Finset.erase_ssubset hj)
  have hfactor : Matrix.of (fun S T : F => cornerPointUpdate j u f S T) =
      (L * D * Lᵀ) * diagonal (fun T : F => f T) := by
    apply Matrix.ext
    intro S T
    rw [Matrix.mul_diagonal]
    change cornerPointUpdate j u f S T = _
    rw [Matrix.mul_apply]
    simp_rw [D, Matrix.mul_diagonal, Matrix.transpose_apply]
    let Q : F := ⟨S.val.erase j,hF S.property (Finset.erase_subset _ _)⟩
    have hterm (R : F) (hr : R ≠ Q) :
        L S R * (if j ∈ R.val then u - 1 else 1) * L T R =
          if R = S ∧ R = T ∧ j ∈ S.val then u-1 else 0 := by
      have hrS : R.val ≠ S.val.erase j := fun h => hr (Subtype.ext h)
      by_cases hRS : R = S
      · subst R
        have hj : j ∈ S.val := by
          by_contra h
          exact hrS (Finset.erase_eq_of_not_mem h).symm
        have hp : S.val ≠ T.val.erase j := fun h => Finset.not_mem_erase j T.val (h ▸ hj)
        simp [L,hrS,hj,hp]
      · simp [L,hrS,hRS]
    have hQ : L S Q * (if j ∈ Q.val then u-1 else 1) * L T Q =
        if S.val.erase j = T.val.erase j then 1 else 0 := by
      have he (h : S.val.erase j ≠ T.val.erase j) : Q ≠ T := by
        intro hh
        have hv : S.val.erase j = T.val := congrArg Subtype.val hh
        exact h (hv.trans (Finset.erase_eq_of_not_mem (hv ▸ Finset.not_mem_erase _ _)).symm)
      by_cases h : S.val.erase j = T.val.erase j
      · simp [L,Q,h]
      · simp [Matrix.of_apply, L, show ¬j ∈ Q.val from Finset.not_mem_erase _ _, h, he h, Q]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ Q)]
    have hsum : (∑ R ∈ Finset.univ.erase Q,
        L S R * (if j ∈ R.val then u-1 else 1) * L T R) =
        if S = T ∧ j ∈ S.val then u-1 else 0 := by
      by_cases h : S = T ∧ j ∈ S.val
      · obtain ⟨rfl,hj⟩ := h
        have he : S ≠ Q := fun h => Finset.not_mem_erase j S.val ((congrArg (fun R : F => j ∈ R.val) h).mp hj)
        rw [if_pos ⟨rfl,hj⟩, Finset.sum_eq_single_of_mem S (by simp [he])]
        · rw [hterm S he, if_pos ⟨rfl,rfl,hj⟩]
        · intro R hR hRS
          rw [hterm R (Finset.ne_of_mem_erase hR), if_neg (fun hh => hRS hh.1)]
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro R hR
        rw [hterm R (Finset.ne_of_mem_erase hR), if_neg (fun ⟨hs,ht,hj⟩ => h ⟨hs.symm.trans ht,hj⟩)]
    rw [hsum,hQ]
    unfold cornerPointUpdate
    by_cases h : S.val.erase j = T.val.erase j
    · by_cases hj : j ∈ S.val ∧ j ∈ T.val
      · have he : S = T := Subtype.ext (erase_eq_of_mem_same h (iff_of_true hj.1 hj.2))
        simp [h,he,hj.2]
        ring
      · have h' : ¬ (S = T ∧ j ∈ S.val) := fun ⟨he,hmem⟩ => hj ⟨hmem,(congrArg (fun R : F => j ∈ R.val) he).mp hmem⟩
        simp [h,hj,h']
    · have h' : ¬ (S = T ∧ j ∈ S.val) := fun ⟨he,_⟩ => h (he ▸ rfl)
      simp [h,h']
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    hL,one_mul,mul_one, Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_mul_distrib]
  ring

end IsingInAField
