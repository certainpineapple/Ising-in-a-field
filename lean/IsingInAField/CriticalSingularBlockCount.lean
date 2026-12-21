import IsingInAField.CriticalHermitianCharpoly

open Matrix Polynomial

namespace IsingInAField
namespace CornerActualScan

/-- The singular count is the number of Gram roots strictly above
the squared threshold, keeping algebraic multiplicities. -/
theorem criticalSingularHigh_card_eq_gram_roots {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh A t).card =
      ((criticalRightGram A).charpoly.roots.filter (fun x => t^2 < x)).card := by
  classical
  let h := criticalRightGram_posSemidef A
  rw [criticalHermitian_charpoly_roots h.isHermitian,Multiset.filter_map,Multiset.card_map]
  simp only [Function.comp_def]
  have he (i : κ) :
      t^2 < h.isHermitian.eigenvalues i ↔ t < criticalRightSingularValue A i := by
    unfold criticalRightSingularValue
    simpa only [Real.sq_sqrt (h.eigenvalues_nonneg i)] using
      (sq_lt_sq₀ ht (Real.sqrt_nonneg (h.isHermitian.eigenvalues i)))
  simp only [he]
  rfl

/-- A block diagonal rectangular matrix contributes the singular
count of each diagonal block separately. -/
theorem criticalSingularHigh_fromBlocks {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ']
    (A : Matrix ι κ ℝ) (B : Matrix ι' κ' ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (Matrix.fromBlocks A 0 0 B) t).card =
      (criticalSingularHigh A t).card + (criticalSingularHigh B t).card := by
  rw [criticalSingularHigh_card_eq_gram_roots _ ht,criticalSingularHigh_card_eq_gram_roots A ht,
    criticalSingularHigh_card_eq_gram_roots B ht]
  have hG : criticalRightGram (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (criticalRightGram A) 0 0 (criticalRightGram B) := by
    simp only [criticalRightGram,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
  rw [hG,Matrix.charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
    Multiset.filter_add, Multiset.card_add]

/-- Row and column relabellings preserve the singular count. -/
theorem criticalSingularHigh_reindex {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ']
    (e : ι ≃ ι') (f : κ ≃ κ') (A : Matrix ι κ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (Matrix.reindex e f A) t).card =
      (criticalSingularHigh A t).card := by
  rw [criticalSingularHigh_card_eq_gram_roots _ ht, criticalSingularHigh_card_eq_gram_roots A ht]
  have hG : criticalRightGram (Matrix.reindex e f A) =
      Matrix.reindex f f (criticalRightGram A) := by
    rw [criticalRightGram,Matrix.conjTranspose_reindex]
    change (A.conjTranspose.submatrix f.symm e.symm) * (A.submatrix e.symm f.symm) =
      (A.conjTranspose*A).submatrix f.symm f.symm
    rw [Matrix.submatrix_mul_equiv]
  rw [hG,Matrix.charpoly_reindex]

end CornerActualScan
end IsingInAField
