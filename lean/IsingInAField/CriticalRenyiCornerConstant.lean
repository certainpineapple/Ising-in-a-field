import IsingInAField.CriticalRenyiDecay
import IsingInAField.OddCountIntegral

open MeasureTheory Set

namespace IsingInAField
namespace CornerActualScan

private theorem critical_softplus_integrable {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => Real.log (1+Real.exp (-(b*x)))) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
  apply h.mono' (Continuous.aestronglyMeasurable (by
    apply Continuous.log (by fun_prop)
    intro x
    positivity)) (ae_of_all _ ?_)
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-(b*x))]))]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+Real.exp (-(b*x)))
  simpa only [add_sub_cancel_left,neg_mul] using hlog

private theorem critical_softplus_integral {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ in Ioi 0, Real.log (1+Real.exp (-(b*x)))) = Real.pi^2/(12*b) := by
  rw [integral_comp_mul_left_Ioi (fun y : ℝ => Real.log (1+Real.exp (-y))) 0 hb,
    mul_zero,integral_log_one_add_exp_neg_Ioi,smul_eq_mul]
  ring

/-- The continuum Rényi contribution of one physical Hilbert corner. -/
theorem criticalRenyi_single_corner_constant {α : ℝ} (ha : 0 < α) (ha₁ : α ≠ 1) :
    (1/Real.pi^2) * (∫ x : ℝ in Ioi 0, criticalCrossRenyi α (1/Real.cosh x)) =
      (1+1/α)/24 := by
  have h' : (∫ x : ℝ in Ioi 0, criticalCrossRenyi α (1/Real.cosh x)) =
      ∫ x : ℝ in Ioi 0, (1-α)⁻¹ *
        (Real.log (1+Real.exp (-(2*α*x))) - α*Real.log (1+Real.exp (-(2*x)))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simpa only [neg_mul] using criticalCrossRenyi_sech α x (le_of_lt hx)
  rw [h',integral_const_mul,
    integral_sub (critical_softplus_integrable (by positivity : 0 < 2*α))
      ((critical_softplus_integrable (by norm_num : (0:ℝ)<2)).const_mul α),
    integral_const_mul,critical_softplus_integral (by positivity : 0 < 2*α),
    critical_softplus_integral (by norm_num : (0:ℝ)<2)]
  field_simp [Real.pi_ne_zero,ha.ne',sub_ne_zero.mpr ha₁.symm]
  ring

end CornerActualScan
end IsingInAField
