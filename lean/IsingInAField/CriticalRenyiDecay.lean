import IsingInAField.CriticalPhysicalCutRenyi

namespace IsingInAField
namespace CornerActualScan

/-- Uniform exponential decay of the one-mode contribution in hyperbolic coordinates. -/
theorem criticalCrossRenyi_sech_abs_le {α x : ℝ} (ha : 0 < α) (hx : 0 ≤ x) :
    |criticalCrossRenyi α (1/Real.cosh x)| ≤
      |(1-α)⁻¹| * (1+α) * Real.exp (-2*min α 1*x) := by
  rw [criticalCrossRenyi_sech α x hx, abs_mul, mul_assoc |(1-α)⁻¹|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hl (y : ℝ) : 0 ≤ Real.log (1+Real.exp y) ∧
      Real.log (1+Real.exp y) ≤ Real.exp y := by
    have hpos : 0 < 1+Real.exp y := by positivity
    have hu := Real.log_le_sub_one_of_pos hpos
    exact ⟨Real.log_nonneg (by linarith [Real.exp_pos y]), by linarith⟩
  have hα : Real.exp (-2*α*x) ≤ Real.exp (-2*min α 1*x) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left α 1)) hx]
  have h1 : Real.exp (-2*x) ≤ Real.exp (-2*min α 1*x) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right α 1)) hx]
  calc
    _ ≤ |Real.log (1+Real.exp (-2*α*x))| +
        |α*Real.log (1+Real.exp (-2*x))| := abs_sub _ _
    _ ≤ Real.exp (-2*α*x) + α*Real.exp (-2*x) := by
      rw [abs_mul, abs_of_pos ha, abs_of_nonneg (hl _).1, abs_of_nonneg (hl _).1]
      exact add_le_add (hl _).2 (mul_le_mul_of_nonneg_left (hl _).2 ha.le)
    _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add hα (mul_le_mul_of_nonneg_left h1 ha.le)

end CornerActualScan
end IsingInAField
