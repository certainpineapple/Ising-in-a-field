import IsingInAField.CriticalPhaseSampledExpansion

open Complex

namespace IsingInAField
namespace CornerActualScan

/-- The midpoint grid gives antiperiodic sampled coefficients under
one full turn in the frequency index. -/
theorem criticalPhaseSampledRemainder_add_period {L : ℕ} (hL : 0 < L) (r : ℤ) :
    criticalPhaseSampledRemainder L (r+L) = -criticalPhaseSampledRemainder L r := by
  let f (t : ℤ) : ℂ := (-1 : ℂ)^t *
    fourierCoeff criticalPhaseRemainderCircle (-(r+t*(L : ℤ)))
  unfold criticalPhaseSampledRemainder
  rw [← (criticalPhase_remainder_alias_absolute hL (r+L)).tsum_eq,
    ← (criticalPhase_remainder_alias_absolute hL r).tsum_eq]
  have he (t : ℤ) :
      (-1 : ℂ)^t * fourierCoeff criticalPhaseRemainderCircle (-(r+L+t*(L : ℤ))) =
        -f (t+1) := by
    rw [show r+L+t*(L : ℤ)=r+(t+1)*(L : ℤ) by ring]
    simp [f,zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num),zpow_one]
  simp_rw [he,tsum_neg]
  congr 1
  exact (Equiv.addRight (1 : ℤ)).tsum_eq f

end CornerActualScan
end IsingInAField
