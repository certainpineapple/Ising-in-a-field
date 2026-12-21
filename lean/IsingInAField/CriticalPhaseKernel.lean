import IsingInAField.CriticalMomentumMultipliers

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Each entry of the actual real phase matrix is the sampled Fourier
coefficient of its prescribed mode multiplier. -/
theorem criticalPhaseMatrix_entry {L : ℕ} (anti : Bool) (i k : Fin L) :
    (criticalPhaseMatrix L anti i k : ℂ) =
      (L : ℂ)⁻¹ * ∑ j : Fin L, criticalGridMultiplier anti j *
        Complex.exp (((((i.val : ℝ) - k.val) * criticalMomentumAngle anti j : ℝ) : ℂ) * Complex.I) := by
  have h := congrFun (congrFun (criticalPhaseMatrix_cast L anti) i) k
  change (criticalPhaseMatrix L anti i k : ℂ) =
    criticalMomentumOperator anti (criticalGridMultiplier anti) i k at h
  rw [h]
  unfold criticalMomentumOperator criticalMomentumInverse
  rw [Matrix.mul_smul]
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,criticalMomentumMatrix,Matrix.conjTranspose_apply,Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [star_pow,criticalMomentumRoot_conj]
  unfold criticalMomentumRoot
  rw [← Complex.exp_neg,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  rw [mul_comm _ (criticalGridMultiplier anti j),mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

end CornerActualScan
end IsingInAField
