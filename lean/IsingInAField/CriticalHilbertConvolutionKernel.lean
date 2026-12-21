import IsingInAField.CriticalHilbertLogCoordinates
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Set
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The logarithmic Carleman kernel on the whole line. -/
noncomputable def criticalHilbertConvolutionKernel (t : ℝ) : ℝ :=
  1/(2*Real.pi*Real.cosh (t/2))

theorem criticalHilbertConvolutionKernel_continuous :
    Continuous criticalHilbertConvolutionKernel := by
  unfold criticalHilbertConvolutionKernel
  exact continuous_const.div
    (continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2)))
    (fun t => by have := Real.cosh_pos (t/2); positivity)

theorem criticalHilbertConvolutionKernel_pos (t : ℝ) :
    0 < criticalHilbertConvolutionKernel t := by
  unfold criticalHilbertConvolutionKernel
  have := Real.cosh_pos (t/2)
  positivity

theorem criticalHilbertConvolutionKernel_le_const (t : ℝ) :
    criticalHilbertConvolutionKernel t ≤ 1/(2*Real.pi) := by
  unfold criticalHilbertConvolutionKernel
  exact one_div_le_one_div_of_le (by positivity)
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_cosh (t/2)) (by positivity : 0 ≤ 2*Real.pi))

theorem criticalHilbertConvolutionKernel_le_exp (t : ℝ) :
    criticalHilbertConvolutionKernel t ≤ (1/Real.pi)*Real.exp (-|t/2|) := by
  rw [criticalHilbertConvolutionKernel,Real.exp_neg]
  have h : Real.pi*Real.exp |t/2| ≤ 2*Real.pi*Real.cosh (t/2) := by
    rw [← Real.cosh_abs (t/2),Real.cosh_eq]
    nlinarith [mul_nonneg Real.pi_pos.le (Real.exp_pos (-|t/2|)).le]
  rw [← one_div,one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) h

private theorem criticalHilbert_exp_envelope_integrable :
    Integrable (fun t : ℝ => Real.exp (-|t/2|)) := by
  have h₁ : IntegrableOn (fun t : ℝ => Real.exp (-|t/2|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (by norm_num : 0 < (1/2 : ℝ)) 0).congr_fun ?_
      measurableSet_Iic
    intro t ht
    change Real.exp ((1/2)*t) = Real.exp (-|t/2|)
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (show t ≤ 0 from ht) (by norm_num))]
    congr 1
    ring
  have h₂ : IntegrableOn (fun t : ℝ => Real.exp (-|t/2|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 0).congr_fun ?_
      measurableSet_Ioi
    intro t ht
    change Real.exp ((-1/2)*t) = Real.exp (-|t/2|)
    rw [abs_of_nonneg (div_nonneg (show 0 ≤ t from le_of_lt ht) (by norm_num))]
    congr 1
    ring
  have h := h₁.union h₂
  rwa [Iic_union_Ioi,IntegrableOn,Measure.restrict_univ] at h

theorem criticalHilbertConvolutionKernel_integrable :
    Integrable criticalHilbertConvolutionKernel :=
  (criticalHilbert_exp_envelope_integrable.const_mul (1/Real.pi)).mono'
    criticalHilbertConvolutionKernel_continuous.aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_pos (criticalHilbertConvolutionKernel_pos t)]
      exact criticalHilbertConvolutionKernel_le_exp t)

end CornerActualScan
end IsingInAField
