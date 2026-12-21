import IsingInAField.CriticalHilbertLogCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory Set
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- Given the minimum and maximum offsets of an anchored cycle, the
allowed translations form one interval of the indicated length. -/
theorem criticalHilbertCycle_window {ι : Type*} (a : ι → ℝ) (l h T : ℝ)
    (hl : ∀ i, l ≤ a i) (hh : ∀ i, a i ≤ h)
    (il ih : ι) (hil : a il = l) (hih : a ih = h) :
    (volume {t : ℝ | ∀ i, t+a i ∈ Icc 0 T}).toReal = max 0 (T-(h-l)) := by
  have he : {t : ℝ | ∀ i, t+a i ∈ Icc 0 T} = Icc (-l) (T-h) := by
    ext t
    constructor
    · intro ht
      have h₁ := (ht il).1
      have h₂ := (ht ih).2
      rw [hil] at h₁
      rw [hih] at h₂
      exact ⟨by linarith,by linarith⟩
    · intro ht i
      exact ⟨by linarith [ht.1,hl i],by linarith [ht.2,hh i]⟩
  rw [he, Real.volume_Icc, ENNReal.toReal_ofReal']
  rw [max_comm (T-h-(-l)) 0]
  congr 1
  ring

/-- For fixed offsets, the admissible translations occupy asymptotically
the whole length of a growing logarithmic window. -/
theorem criticalHilbertCycle_window_normalized (D : ℝ) :
    Tendsto (fun T : ℝ => max 0 (T-D) / T) atTop (𝓝 1) := by
  have h : Tendsto (fun T : ℝ => 1-D/T) atTop (𝓝 (1-0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop D,eventually_gt_atTop (0 : ℝ)] with T hD hT
  rw [max_eq_right (sub_nonneg.mpr hD),sub_div,div_self hT.ne']

end CornerActualScan
end IsingInAField
