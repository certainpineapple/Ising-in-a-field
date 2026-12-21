import IsingInAField.CriticalCauchyBinet

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_det_mul_eq_ordered_minors_real {L k : ℕ}
    (A : Matrix (Fin k) (Fin L) ℝ) (B : Matrix (Fin L) (Fin k) ℝ) :
    (A*B).det = ∑ J : CriticalColumnSet L k, (A.submatrix id (criticalColumnOrder J)).det *
      (B.submatrix (criticalColumnOrder J) id).det := by
  let F := Complex.ofRealHom
  apply Complex.ofReal_injective
  have h := critical_det_mul_eq_ordered_minors (A.map F) (B.map F)
  have hA (J : CriticalColumnSet L k) : (A.map F).submatrix id (criticalColumnOrder J) =
      F.mapMatrix (A.submatrix id (criticalColumnOrder J)) := rfl
  have hB (J : CriticalColumnSet L k) : (B.map F).submatrix (criticalColumnOrder J) id =
      F.mapMatrix (B.submatrix (criticalColumnOrder J) id) := rfl
  have hC : (A*B).map F = F.mapMatrix (A*B) := rfl
  simp only [← Matrix.map_mul,hA,hB,hC,← RingHom.map_det] at h
  change F (A*B).det = F (∑ J, (A.submatrix id (criticalColumnOrder J)).det *
    (B.submatrix (criticalColumnOrder J) id).det)
  simp only [map_sum,map_mul]
  exact h

private theorem critical_prod_columnOrder {L k : ℕ} (J : CriticalColumnSet L k)
    (v : Fin L → ℝ) : (∏ j : Fin k, v (criticalColumnOrder J j)) = ∏ j ∈ J.val, v j := by
  apply Finset.prod_bij (fun j _ => criticalColumnOrder J j)
  · intro j _
    exact J.val.orderEmbOfFin_mem J.property j
  · intro i _ j _ he
    exact (criticalColumnOrder J).injective he
  · intro j hj
    obtain ⟨i,hi⟩ := (J.val.orderIsoOfFin J.property).surjective ⟨j,hj⟩
    exact ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  · simp

/-- Rectangular Cauchy–Binet with the diagonal occupation weights.
It is the termwise coefficient transformation of the mixed Gaussian
projector after a singular value decomposition. -/
theorem critical_weighted_covariance_minor {L k : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (v : Fin L → ℝ)
    (S T : CriticalColumnSet L k) :
    ((U.transpose*diagonal v*V).submatrix (criticalColumnOrder S)
      (criticalColumnOrder T)).det =
      ∑ J : CriticalColumnSet L k, (∏ j ∈ J.val, v j) *
        (U.submatrix (criticalColumnOrder J) (criticalColumnOrder S)).det *
        (V.submatrix (criticalColumnOrder J) (criticalColumnOrder T)).det := by
  let A := U.transpose.submatrix (criticalColumnOrder S) id
  let B := (diagonal v*V).submatrix id (criticalColumnOrder T)
  have hAB : (U.transpose*diagonal v*V).submatrix (criticalColumnOrder S)
      (criticalColumnOrder T) = A*B := by
    rw [Matrix.mul_assoc]
    rfl
  rw [hAB,critical_det_mul_eq_ordered_minors_real]
  apply Finset.sum_congr rfl
  intro J _
  have hA : A.submatrix id (criticalColumnOrder J) =
      (U.submatrix (criticalColumnOrder J) (criticalColumnOrder S)).transpose := rfl
  have hB : B.submatrix (criticalColumnOrder J) id =
      diagonal (fun j => v (criticalColumnOrder J j)) *
        V.submatrix (criticalColumnOrder J) (criticalColumnOrder T) := by
    ext i j
    simp [B,Matrix.diagonal_mul,Matrix.submatrix_apply]
  rw [hA,hB,Matrix.det_transpose,Matrix.det_mul,Matrix.det_diagonal,critical_prod_columnOrder]
  ring

end CornerActualScan
end IsingInAField
