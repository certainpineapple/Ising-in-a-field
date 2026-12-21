import IsingInAField.CriticalHilbertConvolutionPower
import IsingInAField.CriticalHilbertCycleDensity

open MeasureTheory
open scoped BigOperators Convolution

namespace IsingInAField
namespace CornerActualScan

private noncomputable def criticalHilbertShiftedDensity {m : ℕ} (t : ℝ) (v : Fin m → ℝ) : ℝ :=
  (∏ i, criticalHilbertConvolutionKernel (v i)) *
    criticalHilbertConvolutionKernel (t-∑ i, v i)

private theorem criticalHilbertShiftedDensity_integrable (m : ℕ) (t : ℝ) :
    Integrable (@criticalHilbertShiftedDensity m t) := by
  have hp : Integrable (fun v : Fin m → ℝ => ∏ i, criticalHilbertConvolutionKernel (v i)) :=
    Integrable.fintype_prod (fun _ => criticalHilbertConvolutionKernel_integrable)
  have hc : Continuous (@criticalHilbertShiftedDensity m t) := by
    unfold criticalHilbertShiftedDensity
    exact (continuous_finset_prod _ fun i _ =>
      criticalHilbertConvolutionKernel_continuous.comp (continuous_apply i)).mul
        (criticalHilbertConvolutionKernel_continuous.comp
          (continuous_const.sub (continuous_finset_sum _ fun i _ => continuous_apply i)))
  refine (hp.mul_const (1/(2*Real.pi))).mono' hc.aestronglyMeasurable (ae_of_all _ ?_)
  intro v
  have hn : 0 ≤ ∏ i, criticalHilbertConvolutionKernel (v i) :=
    Finset.prod_nonneg fun i _ => (criticalHilbertConvolutionKernel_pos _).le
  rw [criticalHilbertShiftedDensity,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hn (criticalHilbertConvolutionKernel_pos _).le)]
  exact mul_le_mul_of_nonneg_left (criticalHilbertConvolutionKernel_le_const _) hn

private theorem criticalHilbertShiftedDensity_cons {m : ℕ} (t a : ℝ) (v : Fin m → ℝ) :
    criticalHilbertShiftedDensity t (Fin.cons a v) =
      criticalHilbertConvolutionKernel a * criticalHilbertShiftedDensity (t-a) v := by
  unfold criticalHilbertShiftedDensity
  rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,sub_add_eq_sub_sub,mul_assoc]

private theorem criticalHilbertConvolutionPower_eq_integral (m : ℕ) (t : ℝ) :
    criticalHilbertConvolutionPower m t =
      ∫ v : Fin m → ℝ, criticalHilbertShiftedDensity t v := by
  induction m generalizing t with
  | zero =>
      simp [criticalHilbertConvolutionPower,criticalHilbertShiftedDensity,volume_pi,
        measureReal_def,Measure.pi_empty_univ]
  | succ m ih =>
      let E := ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (m+1) => (volume : Measure ℝ)) 0).symm)
      have hμ : Integrable (@criticalHilbertShiftedDensity (m+1) t)
          (Measure.pi fun _ : Fin (m+1) => (volume : Measure ℝ)) := by
        simpa only [← volume_pi] using criticalHilbertShiftedDensity_integrable (m+1) t
      have hg : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          criticalHilbertShiftedDensity t (Fin.cons p.1 p.2))
          ((volume : Measure ℝ).prod volume) := by
        have hh := (E.integrable_comp hμ.aestronglyMeasurable).mpr hμ
        simpa [volume_pi,Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv,Fin.insertNth_zero] using hh
      calc
        _ = ∫ a : ℝ, criticalHilbertConvolutionKernel a * (∫ v : Fin m → ℝ,
          criticalHilbertShiftedDensity (t-a) v) := by
          rw [criticalHilbertConvolutionPower,convolution_mul]
          simp_rw [ih]
        _ = ∫ a : ℝ, ∫ v : Fin m → ℝ,
          criticalHilbertShiftedDensity t (Fin.cons a v) := by
          simp_rw [criticalHilbertShiftedDensity_cons,integral_const_mul]
        _ = ∫ p : ℝ × (Fin m → ℝ), criticalHilbertShiftedDensity t (Fin.cons p.1 p.2) := by
          rw [Measure.volume_eq_prod _ _]
          exact (integral_prod _ hg).symm
        _ = _ := by
          have hh := E.integral_comp' (@criticalHilbertShiftedDensity (m+1) t)
          simpa [volume_pi,Measure.volume_eq_prod _ _,MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv,Fin.insertNth_zero] using hh

theorem criticalHilbertCycleDensity_eq_convolution (m : ℕ) :
    (∫ v : Fin m → ℝ, criticalHilbertCycleDensity v) =
      criticalHilbertConvolutionPower m 0 := by
  rw [criticalHilbertConvolutionPower_eq_integral]
  simp [criticalHilbertShiftedDensity,criticalHilbertCycleDensity]

end CornerActualScan
end IsingInAField
