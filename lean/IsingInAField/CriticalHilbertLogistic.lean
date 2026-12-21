import IsingInAField.CriticalHilbertConvolutionKernel
import Mathlib.MeasureTheory.Function.Jacobian

open Set

namespace IsingInAField
namespace CornerActualScan

/-- Coordinate sending the real line to the open beta interval. -/
noncomputable def criticalHilbertLogistic (t : ℝ) : ℝ := Real.exp t/(1+Real.exp t)

theorem criticalHilbertLogistic_mem (t : ℝ) : criticalHilbertLogistic t ∈ Ioo (0 : ℝ) 1 := by
  unfold criticalHilbertLogistic
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem criticalHilbertLogistic_hasDerivAt (t : ℝ) :
    HasDerivAt criticalHilbertLogistic
      (criticalHilbertLogistic t*(1-criticalHilbertLogistic t)) t := by
  unfold criticalHilbertLogistic
  convert (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1) (by positivity) using 1
  field_simp
  ring

theorem criticalHilbertLogistic_strictMono : StrictMono criticalHilbertLogistic := by
  intro a b hab
  unfold criticalHilbertLogistic
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have h := Real.exp_lt_exp.mpr hab
  nlinarith

theorem criticalHilbertLogistic_range : Set.range criticalHilbertLogistic = Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact criticalHilbertLogistic_mem t
  · intro hx
    have hx' : 0 < 1-x := sub_pos.mpr hx.2
    refine ⟨Real.log (x/(1-x)),?_⟩
    unfold criticalHilbertLogistic
    rw [Real.exp_log (div_pos hx.1 hx')]
    field_simp

theorem criticalHilbertLogistic_log_odds (t : ℝ) :
    Real.log (criticalHilbertLogistic t) - Real.log (1-criticalHilbertLogistic t) = t := by
  have ht := criticalHilbertLogistic_mem t
  rw [← Real.log_div ht.1.ne' (sub_pos.mpr ht.2).ne']
  have hh : criticalHilbertLogistic t /(1-criticalHilbertLogistic t) = Real.exp t := by
    unfold criticalHilbertLogistic
    field_simp
  rw [hh,Real.log_exp]

theorem criticalHilbertLogistic_kernel (t : ℝ) :
    Real.exp ((Real.log (criticalHilbertLogistic t) +
      Real.log (1-criticalHilbertLogistic t))/2) / Real.pi =
        criticalHilbertConvolutionKernel t := by
  have he : Real.exp ((Real.log (criticalHilbertLogistic t) +
      Real.log (1-criticalHilbertLogistic t))/2) = Real.exp (t/2)/(1+Real.exp t) := by
    have ht := criticalHilbertLogistic_mem t
    have h₁ : Real.log (criticalHilbertLogistic t) = t-Real.log (1+Real.exp t) := by
      unfold criticalHilbertLogistic
      rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp]
    have h₂ : 1-criticalHilbertLogistic t = 1/(1+Real.exp t) := by
      unfold criticalHilbertLogistic
      field_simp
    rw [h₁,h₂,Real.log_div (by norm_num) (by positivity),Real.log_one]
    rw [show (t-Real.log (1+Real.exp t)+(0-Real.log (1+Real.exp t)))/2 =
      t/2-Real.log (1+Real.exp t) by ring,Real.exp_sub,Real.exp_log (by positivity)]
  rw [he,criticalHilbertConvolutionKernel,Real.cosh_eq]
  have h₃ : Real.exp (t/2)*Real.exp (t/2) = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  have h₄ : Real.exp (t/2)*Real.exp (-(t/2)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hsum : Real.exp (t/2)+Real.exp (-(t/2)) ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp [hsum]
  rw [show -t/2 = -(t/2) by ring]
  linear_combination 2*Real.pi*h₃ + 2*Real.pi*h₄

end CornerActualScan
end IsingInAField
