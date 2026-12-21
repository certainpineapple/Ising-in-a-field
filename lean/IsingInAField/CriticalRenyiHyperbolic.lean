import IsingInAField.CriticalBinaryRenyi

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalModeOccupation_tanh_formula (x : ℝ) :
    criticalModeOccupation (Real.tanh x) false = 1/(1+Real.exp (-2*x)) ∧
      criticalModeOccupation (Real.tanh x) true = Real.exp (-2*x)/(1+Real.exp (-2*x)) := by
  have hp := Real.exp_pos x
  have hq : Real.exp (-2*x) = ((Real.exp x)⁻¹)^2 := by
    rw [show -2*x = -(x+x) by ring,Real.exp_neg,Real.exp_add,mul_inv_rev,pow_two]
  rw [hq]
  constructor
  all_goals
    unfold criticalModeOccupation
    simp only [chainSpin,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul]
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,Real.exp_neg]
    have ha : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have hb : 1+(Real.exp x)⁻¹^2 ≠ 0 := by positivity
    field_simp [Real.exp_ne_zero,ha,hb]
    ring

/-- In hyperbolic coordinates the single-mode Rényi contribution is
the exact function used in the entropy proposition. -/
theorem criticalBinaryRenyi_tanh (α x : ℝ) :
    criticalBinaryRenyi α (Real.tanh x) =
      (1-α)⁻¹ *
        (Real.log (1+Real.exp (-2*α*x)) - α*Real.log (1+Real.exp (-2*x))) := by
  let z := Real.exp (-2*x)
  have hz : 0 < z := Real.exp_pos _
  have hzp : 0 < 1+z := by positivity
  obtain ⟨hp,hm⟩ := criticalModeOccupation_tanh_formula x
  unfold criticalBinaryRenyi
  rw [Fintype.sum_bool,hp,hm]
  change (1-α)⁻¹ * Real.log ((z/(1+z))^α + (1/(1+z))^α) = _
  rw [Real.div_rpow hz.le hzp.le,Real.div_rpow zero_le_one hzp.le,Real.one_rpow,
    ← add_div,Real.log_div (by positivity) (by positivity),Real.log_rpow hzp]
  rw [add_comm (z^α) 1]
  have hpow : z^α = Real.exp (-2*α*x) := by
    change Real.exp (-2*x) ^ α = _
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hpow]

end CornerActualScan
end IsingInAField
