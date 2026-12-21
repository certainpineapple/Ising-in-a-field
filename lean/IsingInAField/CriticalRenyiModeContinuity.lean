import IsingInAField.CriticalRenyiSmallMode
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

theorem criticalCrossRenyi_continuous {α : ℝ} (ha : 0 < α) :
    Continuous (criticalCrossRenyi α) := by
  let v (s : ℝ) := Real.sqrt (1-s^2)
  have hv : Continuous v := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hp (b : Bool) : Continuous (fun s : ℝ => criticalModeOccupation (v s) b) :=
    (continuous_const.add (continuous_const.mul hv)).div_const 2
  have hs : Continuous (fun s : ℝ => ∑ b : Bool, criticalModeOccupation (v s) b ^ α) :=
    continuous_finset_sum _ fun b _ => (Real.continuous_rpow_const ha.le).comp (hp b)
  have hne (s : ℝ) : (∑ b : Bool, criticalModeOccupation (v s) b ^ α) ≠ 0 := by
    have hv₁ : 0 ≤ v s := Real.sqrt_nonneg _
    have hv₂ : v s ≤ 1 := by
      have h := Real.sqrt_le_sqrt (show 1-s^2 ≤ 1 by nlinarith [sq_nonneg s])
      simpa [v] using h
    have hp : 0 < criticalModeOccupation (v s) false := by
      simp [criticalModeOccupation,chainSpin]
      linarith
    rw [Fintype.sum_bool]
    exact (add_pos_of_nonneg_of_pos
      (Real.rpow_nonneg (criticalModeOccupation_nonneg hv₁ hv₂ true) _)
      (Real.rpow_pos_of_pos hp _)).ne'
  exact continuous_const.mul (hs.log hne)

end CornerActualScan
end IsingInAField
