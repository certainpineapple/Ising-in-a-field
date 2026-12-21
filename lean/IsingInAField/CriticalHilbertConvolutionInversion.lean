import IsingInAField.CriticalHilbertConvolutionPower

open MeasureTheory Set
open scoped FourierTransform

namespace IsingInAField
namespace CornerActualScan

private theorem criticalHilbert_sech_pow_integrable (m : ℕ) :
    Integrable (fun x : ℝ => (1/Real.cosh x)^(m+1)) := by
  have h0 : Integrable (fun x : ℝ => 1/Real.cosh x) := by
    have hh := (integrable_comp_mul_left_iff criticalHilbertConvolutionKernel
      (by norm_num : (2:ℝ) ≠ 0)).mpr criticalHilbertConvolutionKernel_integrable
    convert hh.const_mul (2*Real.pi) using 1
    funext x
    unfold criticalHilbertConvolutionKernel
    rw [show (2:ℝ)*x/2=x by ring]
    field_simp [Real.pi_ne_zero,(Real.cosh_pos x).ne']
  apply h0.mono' ((continuous_const.div Real.continuous_cosh
    (fun x => (Real.cosh_pos x).ne')).pow (m+1)).aestronglyMeasurable
  apply ae_of_all
  intro x
  have hx : 0 ≤ 1/Real.cosh x := by have := Real.cosh_pos x; positivity
  have hx' : 1/Real.cosh x ≤ 1 := by
    simpa using one_div_le_one_div_of_le (zero_lt_one : (0:ℝ)<1) (Real.one_le_cosh x)
  change ‖(1/Real.cosh x)^(m+1)‖ ≤ 1/Real.cosh x
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx _),pow_succ]
  exact mul_le_of_le_one_left hx (pow_le_one₀ hx hx')

private theorem criticalHilbertConvolutionPower_mathlib_fourier (m : ℕ) (w : ℝ) :
    𝓕 (fun t : ℝ => (criticalHilbertConvolutionPower m t : ℂ)) w =
      ((1/Real.cosh (Real.pi*(2*Real.pi*w)))^(m+1) : ℝ) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  convert criticalHilbertConvolutionPower_fourier m (2*Real.pi*w) using 1
  apply integral_congr_ae (ae_of_all _ ?_)
  intro t
  rw [criticalHilbertTwist,smul_eq_mul,mul_comm]
  congr 2
  push_cast
  ring

/-- Fourier inversion at zero, with the final half-line coordinate
equal to the library frequency multiplied by 2π². -/
theorem criticalHilbertConvolutionPower_at_zero (m : ℕ) :
    criticalHilbertConvolutionPower m 0 =
      (1/Real.pi^2) * ∫ x : ℝ in Ioi 0, (1/Real.cosh x)^(m+1) := by
  let f (t : ℝ) := (criticalHilbertConvolutionPower m t : ℂ)
  let g (x : ℝ) := (1/Real.cosh x)^(m+1)
  have hg : Integrable g := criticalHilbert_sech_pow_integrable m
  have hπ : 0 < 2*Real.pi^2 := by positivity
  have hf : Integrable f := (criticalHilbertConvolutionPower_integrable m).ofReal
  have hF_eq (w : ℝ) : (𝓕 f) w = (g ((2*Real.pi^2)*w) : ℂ) := by
    change (𝓕 (fun t : ℝ => (criticalHilbertConvolutionPower m t : ℂ))) w = _
    rw [criticalHilbertConvolutionPower_mathlib_fourier,
      show Real.pi*(2*Real.pi*w) = (2*Real.pi^2)*w by ring]
  have hF : Integrable (𝓕 f) := by
    rw [show (𝓕 f) = (fun w : ℝ => (g ((2*Real.pi^2)*w) : ℂ)) from funext hF_eq]
    exact ((integrable_comp_mul_left_iff g hπ.ne').mpr hg).ofReal
  have hinv := hf.fourier_inversion hF (v := 0)
    (Complex.continuous_ofReal.comp (criticalHilbertConvolutionPower_continuous m)).continuousAt
  rw [Real.fourierIntegralInv_eq'] at hinv
  simp only [inner_zero_right,inner_zero_left,mul_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_smul] at hinv
  have hs : (∫ w, (𝓕 f) w) = ((∫ w, g ((2*Real.pi^2)*w)) : ℝ) := by
    simp_rw [hF_eq,integral_complex_ofReal]
  have he : (∫ x, g x) = 2*(∫ x in Ioi (0 : ℝ), g x) := by
    have hc := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hg
    rw [compl_Ioi] at hc
    have hneg : (∫ x in Iic (0 : ℝ), g x) = ∫ x in Ioi (0 : ℝ), g x := by
      simpa [g,Real.cosh_neg] using (integral_comp_neg_Ioi (f := g) (0 : ℝ)).symm
    linarith [hc,hneg]
  rw [hs] at hinv
  have hr : criticalHilbertConvolutionPower m 0 = ∫ w, g ((2*Real.pi^2)*w) :=
    (Complex.ofReal_injective hinv).symm
  rw [hr,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hπ),smul_eq_mul,he]
  ring

end CornerActualScan
end IsingInAField
