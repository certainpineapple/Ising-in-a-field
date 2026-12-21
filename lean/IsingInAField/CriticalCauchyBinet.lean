import IsingInAField.CriticalAlternatingMinors

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private def criticalVecMulLinear {L k : ℕ} (B : Matrix (Fin L) (Fin k) ℂ) :
    (Fin L → ℂ) →ₗ[ℂ] (Fin k → ℂ) where
  toFun x := x ᵥ* B
  map_add' x y := Matrix.add_vecMul B x y
  map_smul' c x := Matrix.vecMul_smul B c x

/-- Rectangular Cauchy–Binet in the ordered subset coordinates used
by the two-flavor Majorana expansion. -/
theorem critical_det_mul_eq_ordered_minors {L k : ℕ}
    (A : Matrix (Fin k) (Fin L) ℂ) (B : Matrix (Fin L) (Fin k) ℂ) :
    (A*B).det =
      ∑ J : CriticalColumnSet L k, (A.submatrix id (criticalColumnOrder J)).det *
        (B.submatrix (criticalColumnOrder J) id).det := by
  let F := (Pi.basisFun ℂ (Fin k)).det.compLinearMap (criticalVecMulLinear B)
  have hF : F A = (A*B).det := by
    change (Pi.basisFun ℂ (Fin k)).det (fun i => A i ᵥ* B) = _
    rw [Pi.basisFun_det_apply]
    rfl
  have hB (J : CriticalColumnSet L k) :
      F (fun i => Pi.basisFun ℂ (Fin L) (criticalColumnOrder J i)) =
        (B.submatrix (criticalColumnOrder J) id).det := by
    change (Pi.basisFun ℂ (Fin k)).det
      (fun i => (Pi.basisFun ℂ (Fin L) (criticalColumnOrder J i)) ᵥ* B) = _
    rw [Pi.basisFun_det_apply]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply,id_eq,Matrix.of_apply,Pi.basisFun_apply,Matrix.vecMul,dotProduct]
    simp [Pi.single_apply]
  rw [← hF,critical_alternating_eq_minor_sum]
  simp only [hB,smul_eq_mul]

end CornerActualScan
end IsingInAField
