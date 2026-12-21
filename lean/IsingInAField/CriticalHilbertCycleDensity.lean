import IsingInAField.CriticalHilbertConvolutionKernel
import IsingInAField.CriticalHilbertCycleWindow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped BigOperators Topology

namespace IsingInAField
namespace CornerActualScan

/-- The product of the kernels on the increments around a cycle. The
closing increment is the negative sum of all independent increments. -/
noncomputable def criticalHilbertCycleDensity {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  (∏ i, criticalHilbertConvolutionKernel (v i)) *
    criticalHilbertConvolutionKernel (-∑ i, v i)

private theorem criticalHilbertCycleDensity_continuous (m : ℕ) :
    Continuous (@criticalHilbertCycleDensity m) := by
  unfold criticalHilbertCycleDensity
  exact (continuous_finset_prod _ fun i _ =>
    criticalHilbertConvolutionKernel_continuous.comp (continuous_apply i)).mul
      (criticalHilbertConvolutionKernel_continuous.comp
        (continuous_finset_sum _ fun i _ => continuous_apply i).neg)

private theorem criticalHilbertCycleDensity_nonneg {m : ℕ} (v : Fin m → ℝ) :
    0 ≤ criticalHilbertCycleDensity v :=
  mul_nonneg (Finset.prod_nonneg fun i _ => (criticalHilbertConvolutionKernel_pos _).le)
    (criticalHilbertConvolutionKernel_pos _).le

theorem criticalHilbertCycleDensity_integrable (m : ℕ) :
    Integrable (@criticalHilbertCycleDensity m) := by
  have h : Integrable (fun v : Fin m → ℝ => ∏ i, criticalHilbertConvolutionKernel (v i)) :=
    Integrable.fintype_prod (fun _ => criticalHilbertConvolutionKernel_integrable)
  apply (h.mul_const (1/(2*Real.pi))).mono'
    (criticalHilbertCycleDensity_continuous m).aestronglyMeasurable
  apply ae_of_all
  intro v
  rw [Real.norm_eq_abs,abs_of_nonneg (criticalHilbertCycleDensity_nonneg v)]
  exact mul_le_mul_of_nonneg_left (criticalHilbertConvolutionKernel_le_const _)
    (Finset.prod_nonneg fun i _ => (criticalHilbertConvolutionKernel_pos _).le)

/-- Dominated convergence removes the finite-window weight from the
cycle density. Here the span is the width of the visited offsets. -/
theorem criticalHilbertCycleDensity_weighted_limit (m : ℕ)
    (span : (Fin m → ℝ) → ℝ) (hm : Measurable span) (hn : ∀ v, 0 ≤ span v) :
    Tendsto (fun T : ℝ => ∫ v : Fin m → ℝ,
      (max 0 (T-span v)/T) * criticalHilbertCycleDensity v) atTop
      (𝓝 (∫ v : Fin m → ℝ, criticalHilbertCycleDensity v)) := by
  apply tendsto_integral_filter_of_dominated_convergence (@criticalHilbertCycleDensity m)
  · exact Eventually.of_forall fun T =>
      (((measurable_const.max (measurable_const.sub hm)).div_const T).mul
        (criticalHilbertCycleDensity_continuous m).measurable).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    apply ae_of_all
    intro v
    have hh : 0 ≤ max 0 (T-span v)/T := div_nonneg (le_max_left _ _) hT.le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hh (criticalHilbertCycleDensity_nonneg v))]
    exact mul_le_of_le_one_left (criticalHilbertCycleDensity_nonneg v)
      ((div_le_one hT).mpr (max_le hT.le (by linarith [hn v])))
  · exact criticalHilbertCycleDensity_integrable m
  · exact ae_of_all _ fun v => by
      simpa only [one_mul] using
        (criticalHilbertCycle_window_normalized (span v)).mul_const (criticalHilbertCycleDensity v)

end CornerActualScan
end IsingInAField
