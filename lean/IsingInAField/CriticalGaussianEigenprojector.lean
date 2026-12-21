import IsingInAField.CriticalGaussianSigns
import IsingInAField.CriticalJointProjector

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The unnormalized log eigenvalue for a complete sign assignment. -/
noncomputable def criticalSignedEnergy (L : ℕ) (anti : Bool) (s : Bits L) : ℝ :=
  (1/2) * ∑ j, criticalSignedModeWeights L anti j * chainSpin (s j)

/-- The joint sign projector in the diagonal modes of the critical Gaussian. -/
noncomputable def criticalGaussianJointProjector (n : ℕ) (anti : Bool) (s : Bits (n+2)) :
    Matrix (Bits (n+2)) (Bits (n+2)) ℂ :=
  criticalJointProjector (criticalSignedModeBasis (n+2) anti) (criticalSignedModeBasisB (n+2) anti)
    (criticalSignedModeBasis_orthogonal _ _) (criticalSignedModeBasisB_orthogonal _ (by omega) _) s

theorem criticalGaussianJointProjector_trace (n : ℕ) (anti : Bool) (s : Bits (n+2)) :
    trace (criticalGaussianJointProjector n anti s) = 1 := criticalJointProjector_trace _ _ _ _ _

theorem criticalGaussianJointProjector_idempotent (n : ℕ) (anti : Bool) (s : Bits (n+2)) :
    criticalGaussianJointProjector n anti s * criticalGaussianJointProjector n anti s =
      criticalGaussianJointProjector n anti s :=
  criticalJointPartial_idempotent _ _ _ _ _ _

theorem criticalGaussianJointProjector_isHermitian (n : ℕ) (anti : Bool) (s : Bits (n+2)) :
    (criticalGaussianJointProjector n anti s).IsHermitian :=
  criticalJointPartial_isHermitian (n+1) _ _ _ _ _ _

theorem criticalDispersionGenerator_eigenprojector (n : ℕ) (anti : Bool) (s : Bits (n+2)) :
    criticalDispersionGenerator n anti * criticalGaussianJointProjector n anti s =
      (criticalSignedEnergy (n+2) anti s : ℂ) • criticalGaussianJointProjector n anti s := by
  rw [criticalDispersionGenerator_eq_sign_sum]
  simp only [Matrix.smul_mul,Matrix.sum_mul]
  let U := criticalSignedModeBasis (n+2) anti
  let V := criticalSignedModeBasisB (n+2) anti
  let P := criticalGaussianJointProjector n anti s
  have he (j : Fin (n+2)) : criticalRotatedSign U V j * P = (chainSpin (s j) : ℂ) • P :=
    criticalJointProjector_sign_action U V (criticalSignedModeBasis_orthogonal _ _)
      (criticalSignedModeBasisB_orthogonal _ (by omega) _) s j
  change (1/2 : ℂ) • (∑ j, (criticalSignedModeWeights (n+2) anti j : ℂ) • (criticalRotatedSign U V j * P)) =
    (criticalSignedEnergy (n+2) anti s : ℂ) • P
  simp_rw [he,smul_smul,← Finset.sum_smul]
  rw [smul_smul]
  congr 1
  simp [criticalSignedEnergy,Complex.ofReal_sum,Complex.ofReal_mul]

private theorem critical_exp_mul_eigenprojector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A P : Matrix ι ι ℂ) (c : ℂ) (h : A*P = c • P) :
    NormedSpace.exp ℂ A * P = Complex.exp c • P := by
  have hp (j : ℕ) : A ^ j * P = c ^ j • P := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' A,Matrix.mul_assoc,ih,Matrix.mul_smul,h,smul_smul,pow_succ]
  letI : SeminormedRing (Matrix ι ι ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hP := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_right P
  have hC := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const P
  rw [← Complex.exp_eq_exp_ℂ] at hC
  simp only [smul_eq_mul] at hC
  simp only [Matrix.smul_mul,hp,smul_smul] at hP
  exact hP.unique hC

/-- Every sign assignment yields an exact eigenprojection of the full
Gaussian transfer, with eigenvalue exp(1/2 Σ γⱼ sⱼ). -/
theorem criticalGaussianTransfer_eigenprojector (n : ℕ) (anti : Bool) (s : Bits (n+2)) :
    NormedSpace.exp ℂ (criticalDispersionGenerator n anti) * criticalGaussianJointProjector n anti s =
      (Real.exp (criticalSignedEnergy (n+2) anti s) : ℂ) • criticalGaussianJointProjector n anti s := by
  rw [Complex.ofReal_exp]
  exact critical_exp_mul_eigenprojector _ _ _ (criticalDispersionGenerator_eigenprojector n anti s)

end CornerActualScan
end IsingInAField
