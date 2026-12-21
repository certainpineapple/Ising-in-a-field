import IsingInAField.CriticalPhaseAsymptoticCoefficients
import IsingInAField.CriticalPhaseAliasTail

open Complex
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Coefficient of the signed inverse frequency to power j+1. -/
noncomputable def criticalPhaseInversePowerCoeff (j : ℕ) : ℂ :=
  ((1/(2*Real.pi) : ℝ) : ℂ)*(-Complex.I⁻¹)^j*Complex.I⁻¹*criticalPhaseBoundaryDifference j

noncomputable def criticalPhaseInversePowerError (P : ℕ) (r : ℤ) : ℂ :=
  fourierCoeff criticalPhaseRemainderCircle (-r) -
    ∑ j ∈ Finset.range P, criticalPhaseInversePowerCoeff j*((r : ℂ)⁻¹)^(j+1)

theorem criticalPhaseInversePowerCoeff_zero : criticalPhaseInversePowerCoeff 0 = 0 := by
  simp [criticalPhaseInversePowerCoeff,criticalPhaseBoundaryDifference_zero]

theorem criticalPhaseInversePowerError_bound (P : ℕ) {r : ℤ} (hr : r ≠ 0) :
    ‖criticalPhaseInversePowerError P r‖ ≤
      ((1/(2*Real.pi))*(‖criticalPhaseBoundaryDifference P‖+
        criticalPhaseOscillatoryBound (P+1))) / ((r.natAbs : ℝ)^(P+1)) := by
  have h := criticalPhase_fourierCoeff_remainder_bound P hr
  change ‖fourierCoeff criticalPhaseRemainderCircle (-r) -
    ((1/(2*Real.pi) : ℝ) : ℂ)*(∑ j ∈ Finset.range P,
      (-((r : ℂ)*Complex.I)⁻¹)^j*((r : ℂ)*Complex.I)⁻¹*criticalPhaseBoundaryDifference j)‖ ≤ _ at h
  have he :
      (∑ j ∈ Finset.range P, criticalPhaseInversePowerCoeff j*((r : ℂ)⁻¹)^(j+1)) =
        ((1/(2*Real.pi) : ℝ) : ℂ)*(∑ j ∈ Finset.range P,
          (-((r : ℂ)*Complex.I)⁻¹)^j*((r : ℂ)*Complex.I)⁻¹*criticalPhaseBoundaryDifference j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold criticalPhaseInversePowerCoeff
    rw [mul_inv_rev,show -(Complex.I⁻¹*(r : ℂ)⁻¹) = (-Complex.I⁻¹)*(r : ℂ)⁻¹ by ring,
      mul_pow,pow_succ ((r : ℂ)⁻¹)]
    ring
  simpa only [criticalPhaseInversePowerError,he] using h

end CornerActualScan
end IsingInAField
