import IsingInAField.CriticalHilbertConvolutionKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace IsingInAField
namespace CornerActualScan

/-- The beta integral on the vertical symmetry line gives the sech
multiplier, with angular Fourier frequency. -/
theorem criticalHilbert_beta_sech (ξ : ℝ) :
    Complex.betaIntegral (1/2-(ξ : ℂ)*Complex.I) (1/2+(ξ : ℂ)*Complex.I) =
      (Real.pi / Real.cosh (Real.pi*ξ) : ℝ) := by
  let z : ℂ := 1/2-(ξ : ℂ)*Complex.I
  have hz : z.re = 1/2 := by
    dsimp [z]
    simp [Complex.sub_re,Complex.mul_re,Complex.div_re]
  have hz' : (1-z).re = 1/2 := by rw [Complex.sub_re,Complex.one_re,hz]; norm_num
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (show 0 < z.re by rw [hz]; norm_num) (show 0 < (1-z).re by rw [hz']; norm_num)
  rw [show z+(1-z)=1 by ring,Complex.Gamma_one,one_mul,
    Complex.Gamma_mul_Gamma_one_sub] at h
  change Complex.betaIntegral z (1/2+(ξ : ℂ)*Complex.I) = _
  rw [show 1/2+(ξ : ℂ)*Complex.I=1-z by dsimp [z]; ring,← h]
  have hs : Complex.sin ((Real.pi : ℂ)*z) = (Real.cosh (Real.pi*ξ) : ℂ) := by
    rw [show (Real.pi : ℂ)*z = (Real.pi : ℂ)/2 - ((Real.pi*ξ : ℝ) : ℂ)*Complex.I by
      dsimp [z]; push_cast; ring]
    rw [Complex.sin_sub]
    simp [Complex.sin_pi_div_two,Complex.cos_pi_div_two,Complex.cos_mul_I]
  rw [hs,Complex.ofReal_div]

end CornerActualScan
end IsingInAField
