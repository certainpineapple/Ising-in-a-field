import IsingInAField.CriticalGaussianParitySpectrum
import IsingInAField.CriticalGaussianResolution

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Projection onto the physical spin parity for the chosen momentum grid. -/
noncomputable def criticalParityProjector (L : ℕ) (anti : Bool) :
    Matrix (Bits L) (Bits L) ℂ :=
  (2 : ℂ)⁻¹ • (1 + criticalMomentumParity anti • criticalSpinParity L)

private theorem criticalSignAssignmentParity_sq {L : ℕ} (s : Bits L) :
    criticalSignAssignmentParity s * criticalSignAssignmentParity s = 1 := by
  unfold criticalSignAssignmentParity
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one ?_
  intro i _
  cases hs : s i <;> simp [hs,chainSpin]

private theorem criticalMomentumParity_sq (anti : Bool) :
    criticalMomentumParity anti * criticalMomentumParity anti = 1 := by
  cases anti <;> simp [criticalMomentumParity]

private theorem criticalSignAssignmentParity_eq_or_neg {L : ℕ} (s : Bits L) (anti : Bool) :
    (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity anti ∨
    (criticalSignAssignmentParity s : ℂ) = -criticalMomentumParity anti := by
  have hS : (criticalSignAssignmentParity s : ℂ) * (criticalSignAssignmentParity s : ℂ) = 1 := by
    exact_mod_cast criticalSignAssignmentParity_sq s
  have hE := criticalMomentumParity_sq anti
  have h : ((criticalSignAssignmentParity s : ℂ) - criticalMomentumParity anti) *
      ((criticalSignAssignmentParity s : ℂ) + criticalMomentumParity anti) = 0 := by
    linear_combination hS - hE
  rcases mul_eq_zero.mp h with h | h
  · exact .inl (sub_eq_zero.mp h)
  · exact .inr (eq_neg_of_add_eq_zero_left h)

private theorem criticalParityProjector_mul_joint (n : ℕ) (anti : Bool) (s : Bits (n+2)) :
    criticalParityProjector (n+2) anti * criticalGaussianJointProjector n anti s =
      if (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity anti
        then criticalGaussianJointProjector n anti s else 0 := by
  unfold criticalParityProjector
  rw [Matrix.smul_mul,Matrix.add_mul,one_mul,Matrix.smul_mul,
    criticalGaussianJointProjector_parity,smul_smul]
  rcases criticalSignAssignmentParity_eq_or_neg s anti with h | h
  · rw [if_pos h,h,criticalMomentumParity_sq,one_smul,← two_smul ℂ,smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]
  · have hn : (criticalSignAssignmentParity s : ℂ) ≠ criticalMomentumParity anti := by
      rw [h]
      cases anti <;> norm_num [criticalMomentumParity]
    rw [if_neg hn,h,mul_neg,criticalMomentumParity_sq,neg_smul,one_smul,add_neg_cancel,smul_zero]

/-- The allowed sign configurations exhaust their physical spin-parity
sector, with every disallowed configuration removed. -/
theorem criticalParityProjector_eq_gaussian_sum (n : ℕ) (anti : Bool) :
    criticalParityProjector (n+2) anti =
      ∑ s ∈ Finset.univ.filter (fun s : Bits (n+2) =>
        (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity anti),
        criticalGaussianJointProjector n anti s := by
  classical
  calc
    _ = criticalParityProjector (n+2) anti * (∑ s, criticalGaussianJointProjector n anti s) := by
      rw [criticalGaussianJointProjector_sum,mul_one]
    _ = _ := by
      rw [Matrix.mul_sum,Finset.sum_filter]
      exact Finset.sum_congr rfl (fun s _ => criticalParityProjector_mul_joint n anti s)

private theorem criticalParityProjectors_add (L : ℕ) :
    criticalParityProjector L true + criticalParityProjector L false = 1 := by
  simp only [criticalParityProjector,criticalMomentumParity,if_true,Bool.false_eq_true,if_false,
    one_smul,neg_one_smul,← smul_add]
  have h : (1+criticalSpinParity L)+(1+-criticalSpinParity L) = (2 : ℂ) •
      (1 : Matrix (Bits L) (Bits L) ℂ) := by rw [two_smul]; abel
  rw [h,smul_smul,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]

/-- Complete physical spectral resolution in the two parity grids.
Each retained Gaussian sign projector has a one-dimensional range. -/
theorem criticalPeriodicRotatedTransfer_spectral_resolution (n : ℕ) :
    let L := n+2
    let K := criticalSquareCoupling
    Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer L) =
      ∑ anti : Bool,
        ∑ s ∈ Finset.univ.filter (fun s : Bits L =>
          (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity anti),
          (((Real.exp (-K) / Real.cosh K)^L * Real.exp (criticalSignedEnergy L anti s) : ℝ) : ℂ) •
            criticalGaussianJointProjector n anti s := by
  classical
  dsimp only
  let L := n+2
  let K := criticalSquareCoupling
  let T := Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer L)
  have h (anti : Bool) :
      criticalParityProjector L anti * T =
        ∑ s ∈ Finset.univ.filter (fun s : Bits L =>
          (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity anti),
          (((Real.exp (-K) / Real.cosh K)^L * Real.exp (criticalSignedEnergy L anti s) : ℝ) : ℂ) •
            criticalGaussianJointProjector n anti s := by
    rw [criticalParityProjector_eq_gaussian_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    exact criticalPeriodicRotatedTransfer_eigenprojector n anti s (Finset.mem_filter.mp hs).2
  change T = _
  rw [Fintype.sum_bool,← h false,← h true,← Matrix.add_mul,
    criticalParityProjectors_add,one_mul]

end CornerActualScan
end IsingInAField
