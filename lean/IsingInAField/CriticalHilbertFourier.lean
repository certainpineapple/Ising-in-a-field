import IsingInAField.CriticalHilbertBeta
import IsingInAField.CriticalHilbertLogistic

open Set MeasureTheory

namespace IsingInAField
namespace CornerActualScan

private theorem critical_beta_jacobian_point (ξ t : ℝ) :
    |criticalHilbertLogistic t * (1-criticalHilbertLogistic t)| •
      (((criticalHilbertLogistic t : ℝ) : ℂ) ^ (1/2-(ξ : ℂ)*Complex.I-1) *
        (1-((criticalHilbertLogistic t : ℝ) : ℂ)) ^ (1/2+(ξ : ℂ)*Complex.I-1)) =
      (Real.pi : ℂ) * ((criticalHilbertConvolutionKernel t : ℝ) : ℂ) *
        Complex.exp (-(ξ : ℂ)*(t : ℂ)*Complex.I) := by
  let a := criticalHilbertLogistic t
  let b := 1-a
  have ha := (criticalHilbertLogistic_mem t).1
  have hb : 0 < b := sub_pos.mpr (criticalHilbertLogistic_mem t).2
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hcast : 1-(a : ℂ) = (b : ℂ) := by simp [b]
  change |a*b| • ((a : ℂ)^_ * (1-(a : ℂ))^_) = _
  rw [abs_of_pos (mul_pos ha hb),hcast,Complex.real_smul,Complex.ofReal_mul]
  have hpower {x : ℂ} (hx : x ≠ 0) (z : ℂ) : x*(x^(z-1)) = x^z := by
    conv_lhs => lhs; rw [← Complex.cpow_one x]
    rw [← Complex.cpow_add _ _ hx]
    rw [show 1+(z-1)=z by ring]
  calc
    _ = ((a : ℂ) * (a : ℂ) ^ (1/2-(ξ : ℂ)*Complex.I-1)) *
        ((b : ℂ) * (b : ℂ) ^ (1/2+(ξ : ℂ)*Complex.I-1)) := by ring
    _ = (a : ℂ) ^ (1/2-(ξ : ℂ)*Complex.I) * (b : ℂ) ^ (1/2+(ξ : ℂ)*Complex.I) := by
      rw [hpower haC,hpower hbC]
    _ = _ := by
      rw [Complex.cpow_def_of_ne_zero haC,Complex.cpow_def_of_ne_zero hbC,
        ← Complex.ofReal_log ha.le,← Complex.ofReal_log hb.le,← Complex.exp_add]
      have hlog : ((Real.log a : ℝ) : ℂ) - ((Real.log b : ℝ) : ℂ) = (t : ℂ) := by
        exact_mod_cast criticalHilbertLogistic_log_odds t
      have hsplit :
          ((Real.log a : ℝ) : ℂ)*(1/2-(ξ : ℂ)*Complex.I) +
          ((Real.log b : ℝ) : ℂ)*(1/2+(ξ : ℂ)*Complex.I) =
          (((Real.log a+Real.log b)/2 : ℝ) : ℂ) -(ξ : ℂ)*(t : ℂ)*Complex.I := by
        rw [← hlog]
        push_cast
        ring
      rw [hsplit,sub_eq_add_neg,Complex.exp_add,← Complex.ofReal_exp]
      have hk : Real.exp ((Real.log a+Real.log b)/2) =
          Real.pi*criticalHilbertConvolutionKernel t := by
        have h := criticalHilbertLogistic_kernel t
        change Real.exp ((Real.log a+Real.log b)/2)/Real.pi = _ at h
        rw [div_eq_iff Real.pi_ne_zero] at h
        exact h.trans (mul_comm _ _)
      rw [hk,Complex.ofReal_mul]
      ring

/-- Fourier transform of the actual logarithmic Hilbert kernel in
angular-frequency normalization. -/
theorem criticalHilbertConvolutionKernel_fourier (ξ : ℝ) :
    (∫ t : ℝ, ((criticalHilbertConvolutionKernel t : ℝ) : ℂ) *
      Complex.exp (-(ξ : ℂ)*(t : ℂ)*Complex.I)) =
      (1/Real.cosh (Real.pi*ξ) : ℝ) := by
  let g (u : ℝ) := ((u : ℂ)^(1/2-(ξ : ℂ)*Complex.I-1) *
    (1-(u : ℂ))^(1/2+(ξ : ℂ)*Complex.I-1))
  have he := integral_image_eq_integral_abs_deriv_smul (s := Set.univ)
    MeasurableSet.univ (fun t _ => (criticalHilbertLogistic_hasDerivAt t).hasDerivWithinAt)
    criticalHilbertLogistic_strictMono.injective.injOn g
  rw [Set.image_univ,criticalHilbertLogistic_range,Measure.restrict_univ] at he
  simp_rw [g,critical_beta_jacobian_point] at he
  simp_rw [mul_assoc (Real.pi : ℂ), integral_const_mul] at he
  have hb := criticalHilbert_beta_sech ξ
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hb
  change (∫ u in Ioo (0:ℝ) 1, g u) = _ at hb
  change (∫ u in Ioo (0:ℝ) 1, g u) = _ at he
  rw [hb,Complex.ofReal_div] at he
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ hπ
  rw [← he,Complex.ofReal_div,Complex.ofReal_one,mul_one_div]

end CornerActualScan
end IsingInAField
