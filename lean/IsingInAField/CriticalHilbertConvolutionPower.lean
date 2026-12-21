import IsingInAField.CriticalHilbertFourier
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion

open MeasureTheory Set ContinuousLinearMap
open scoped Convolution FourierTransform

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalHilbertConvolutionPower : ℕ → ℝ → ℝ
  | 0 => criticalHilbertConvolutionKernel
  | n+1 => criticalHilbertConvolutionKernel ⋆[mul ℝ ℝ, volume] criticalHilbertConvolutionPower n

theorem criticalHilbertConvolutionPower_integrable (m : ℕ) :
    Integrable (criticalHilbertConvolutionPower m) := by
  induction m with
  | zero => exact criticalHilbertConvolutionKernel_integrable
  | succ m hm => exact criticalHilbertConvolutionKernel_integrable.integrable_convolution (mul ℝ ℝ) hm

theorem criticalHilbertConvolutionPower_continuous (m : ℕ) :
    Continuous (criticalHilbertConvolutionPower m) := by
  have hb : BddAbove (Set.range fun t => ‖criticalHilbertConvolutionKernel t‖) := by
    refine ⟨1/(2*Real.pi), ?_⟩
    rintro _ ⟨t,rfl⟩
    change ‖criticalHilbertConvolutionKernel t‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (criticalHilbertConvolutionKernel_pos t)]
    exact criticalHilbertConvolutionKernel_le_const t
  cases m with
  | zero => exact criticalHilbertConvolutionKernel_continuous
  | succ m =>
      exact hb.continuous_convolution_left_of_integrable (mul ℝ ℝ)
        criticalHilbertConvolutionKernel_continuous
        (criticalHilbertConvolutionPower_integrable m)

noncomputable def criticalHilbertTwist (ξ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  (f t : ℂ)*Complex.exp (-(ξ : ℂ)*(t : ℂ)*Complex.I)

theorem criticalHilbertTwist_integrable {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (criticalHilbertTwist ξ f) := by
  apply hf.norm.mono'
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul (by
      apply Continuous.aestronglyMeasurable
      fun_prop)
  · apply ae_of_all
    intro t
    rw [criticalHilbertTwist,norm_mul,Complex.norm_real,Complex.norm_exp]
    have hr : (-(ξ : ℂ)*(t : ℂ)*Complex.I).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
    rw [hr,Real.exp_zero,mul_one]

theorem criticalHilbertTwist_convolution (ξ : ℝ) (f g : ℝ → ℝ) :
    criticalHilbertTwist ξ (f ⋆[mul ℝ ℝ, volume] g) =
      criticalHilbertTwist ξ f ⋆[mul ℂ ℂ, volume] criticalHilbertTwist ξ g := by
  funext t
  rw [criticalHilbertTwist,convolution_mul,convolution_mul,← integral_complex_ofReal,
    ← integral_mul_const]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro y
  rw [Complex.ofReal_mul,criticalHilbertTwist,criticalHilbertTwist]
  rw [show -(ξ : ℂ)*(t : ℂ)*Complex.I =
    -(ξ : ℂ)*(y : ℂ)*Complex.I + -(ξ : ℂ)*((t-y : ℝ) : ℂ)*Complex.I by
      push_cast; ring, Complex.exp_add]
  ring

theorem criticalHilbertConvolutionPower_fourier (m : ℕ) (ξ : ℝ) :
    (∫ t, criticalHilbertTwist ξ (criticalHilbertConvolutionPower m) t) =
      ((1/Real.cosh (Real.pi*ξ))^(m+1) : ℝ) := by
  induction m with
  | zero => simpa [criticalHilbertTwist,criticalHilbertConvolutionPower] using
      criticalHilbertConvolutionKernel_fourier ξ
  | succ m hm =>
    change (∫ t, criticalHilbertTwist ξ
      (criticalHilbertConvolutionKernel ⋆[mul ℝ ℝ, volume] criticalHilbertConvolutionPower m) t) = _
    rw [criticalHilbertTwist_convolution,
      integral_convolution (mul ℂ ℂ) (criticalHilbertTwist_integrable
        criticalHilbertConvolutionKernel_integrable ξ)
        (criticalHilbertTwist_integrable (criticalHilbertConvolutionPower_integrable m) ξ)]
    change (∫ t, criticalHilbertTwist ξ criticalHilbertConvolutionKernel t) *
      (∫ t, criticalHilbertTwist ξ (criticalHilbertConvolutionPower m) t) = _
    rw [hm,show (∫ t, criticalHilbertTwist ξ criticalHilbertConvolutionKernel t) = _ from
      criticalHilbertConvolutionKernel_fourier ξ]
    exact_mod_cast (pow_succ' (1/Real.cosh (Real.pi*ξ)) (m+1)).symm

end CornerActualScan
end IsingInAField
