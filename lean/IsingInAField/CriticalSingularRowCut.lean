import IsingInAField.CriticalSingularRankApproximation

open Matrix

namespace IsingInAField
namespace CornerActualScan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A row cut approximates a matrix with product-decaying entries.
The rank cost is precisely the number of retained rows. -/
theorem criticalSingularHigh_row_cut (A : Matrix ι κ ℝ)
    (E : Finset ι) (w : ι → ℝ) (u : κ → ℝ) {C ε : ℝ}
    (hε : 0 ≤ ε)
    (hb : ∀ i ∉ E, ∀ j, |A i j| ≤ |C*w i*u j|)
    (ht : C^2*(∑ i, if i ∈ E then 0 else (w i)^2)*(∑ j, (u j)^2) ≤ ε^2) :
    (criticalSingularHigh A ε).card ≤ E.card := by
  classical
  let J : Matrix ι E ℝ := Matrix.of fun i k => if i=k.val then 1 else 0
  let B : Matrix E κ ℝ := A.submatrix Subtype.val id
  have hJB (i : ι) (j : κ) : (J*B) i j = if i ∈ E then A i j else 0 := by
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ E
    · rw [if_pos hi,Finset.sum_eq_single (⟨i,hi⟩ : E)]
      · simp [J,B]
      · intro k _ hk
        have hne : i ≠ k.val := fun h => hk (Subtype.ext h.symm)
        simp [J,hne]
      · simp
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro k _
      have hne : i ≠ k.val := fun he => hi (he.symm ▸ k.property)
      simp [J,hne]
  apply (criticalSingularHigh_card_le_rank_of_frobenius A (J*B) hε ?_).trans
  · simpa using (Matrix.rank_mul_le_left J B).trans (Matrix.rank_le_card_width J)
  · calc
      _ ≤ ∑ i, ∑ j, (if i ∈ E then 0 else (C*w i)^2)*(u j)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [Matrix.sub_apply,hJB]
        by_cases hi : i ∈ E
        · simp [hi]
        · simpa [hi,sq_abs,mul_pow] using pow_le_pow_left₀
            (abs_nonneg (A i j)) (hb i hi j) 2
      _ = C^2*(∑ i, if i ∈ E then 0 else (w i)^2)*(∑ j, (u j)^2) := by
        simp_rw [← Finset.mul_sum]
        have he (i : ι) : (if i ∈ E then 0 else (C*w i)^2) =
            C^2*(if i ∈ E then 0 else (w i)^2) := by
          split <;> simp [mul_pow]
        simp_rw [he,← Finset.sum_mul,← Finset.mul_sum]
      _ ≤ _ := ht

end CornerActualScan
end IsingInAField
