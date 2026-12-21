import IsingInAField.CriticalHilbertAwayZero
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalHilbertThresholdStep (t s : ℝ) : ℝ :=
  if t < s then 1 else 0

noncomputable def criticalHilbertThresholdRamp (t δ s : ℝ) : ℝ :=
  min 1 (max 0 ((s-t)/δ))

theorem criticalHilbertThresholdRamp_continuous (t δ : ℝ) :
    Continuous (criticalHilbertThresholdRamp t δ) := by
  unfold criticalHilbertThresholdRamp
  fun_prop

theorem criticalHilbertThresholdRamp_nonneg (t δ s : ℝ) :
    0 ≤ criticalHilbertThresholdRamp t δ s := le_min zero_le_one (le_max_left _ _)

theorem criticalHilbertThresholdRamp_le_one (t δ s : ℝ) :
    criticalHilbertThresholdRamp t δ s ≤ 1 := min_le_left _ _

theorem criticalHilbertThresholdRamp_zero {t δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ t) :
    criticalHilbertThresholdRamp t δ s = 0 := by
  unfold criticalHilbertThresholdRamp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hδ.le),min_eq_right zero_le_one]

theorem criticalHilbertThresholdRamp_one {t δ s : ℝ} (hδ : 0 < δ) (hs : t+δ ≤ s) :
    criticalHilbertThresholdRamp t δ s = 1 := by
  unfold criticalHilbertThresholdRamp
  exact min_eq_left ((le_div_iff₀ hδ).mpr (by linarith) |>.trans (le_max_right _ _))

theorem criticalHilbertThresholdRamp_sandwich {t δ s : ℝ} (hδ : 0 < δ) :
    criticalHilbertThresholdRamp t δ s ≤ criticalHilbertThresholdStep t s ∧
      criticalHilbertThresholdStep t s ≤ criticalHilbertThresholdRamp (t-δ) δ s := by
  by_cases h : t < s
  · rw [criticalHilbertThresholdStep,if_pos h,
      criticalHilbertThresholdRamp_one (t := t-δ) hδ (by linarith)]
    exact ⟨criticalHilbertThresholdRamp_le_one _ _ _, le_rfl⟩
  · rw [criticalHilbertThresholdStep,if_neg h,criticalHilbertThresholdRamp_zero hδ (le_of_not_gt h)]
    exact ⟨le_rfl,criticalHilbertThresholdRamp_nonneg _ _ _⟩

/-- The limiting real-line parametrization has no atom at any positive
singular-value threshold. -/
theorem criticalHilbertSech_threshold_null (t : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), criticalHilbertSech x ≠ t := by
  have hs : {x : ℝ | criticalHilbertSech x = t} ∩ Ioi 0 |>.Subsingleton := by
    intro x hx y hy
    have hxpos : 0 < x := hx.2
    have hypos : 0 < y := hy.2
    apply Real.cosh_strictMonoOn.injOn (Set.mem_Ici.mpr hxpos.le) (Set.mem_Ici.mpr hypos.le)
    have h : criticalHilbertSech x = criticalHilbertSech y := hx.1.trans hy.1.symm
    unfold criticalHilbertSech at h
    rw [one_div,one_div,inv_inj] at h
    exact h
  rw [ae_iff,Measure.restrict_apply]
  · simpa only [Set.compl_setOf,not_not] using hs.measure_zero volume
  · have hc : Continuous criticalHilbertSech :=
      continuous_const.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
    simpa only [Set.compl_setOf,not_not] using (isClosed_singleton.preimage hc).measurableSet

/-- The two continuous cutoff integrals converge to the same count
density as their transition widths shrink to zero. -/
theorem criticalHilbertThresholdRamp_integrals {t : ℝ} (ht : 0 < t) (upper : Bool) :
    Tendsto (fun k : ℕ =>
      ∫ x : ℝ in Ioi 0, criticalHilbertThresholdRamp
        (if upper then t-t/(k+2) else t) (t/(k+2)) (criticalHilbertSech x)) atTop
      (𝓝 (∫ x : ℝ in Ioi 0, criticalHilbertThresholdStep t (criticalHilbertSech x))) := by
  let δ (k : ℕ) := t/((k : ℝ)+2)
  have hδ₀ (k : ℕ) : 0 < δ k := by unfold δ; positivity
  have hδ₂ (k : ℕ) : δ k ≤ t/2 := by
    apply div_le_div_of_nonneg_left ht.le (by norm_num)
    linarith [show 0 ≤ (k : ℝ) by positivity]
  have hshift : Tendsto (fun k : ℕ => (k : ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith) tendsto_natCast_atTop_atTop
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop hshift
  let F (k : ℕ) (x : ℝ) :=
    criticalHilbertThresholdRamp (if upper then t-δ k else t) (δ k) (criticalHilbertSech x)
  change Tendsto (fun k => ∫ x, F k x ∂volume.restrict (Ioi 0)) _ _
  have hc : Continuous criticalHilbertSech :=
    continuous_const.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => (2/t)*criticalHilbertSech x)
  · exact Eventually.of_forall fun k =>
      ((criticalHilbertThresholdRamp_continuous _ _).comp hc).aestronglyMeasurable
  · refine Eventually.of_forall fun k => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (criticalHilbertThresholdRamp_nonneg _ _ _)]
    by_cases hx : criticalHilbertSech x ≤ t/2
    · have he : criticalHilbertSech x ≤ if upper then t-δ k else t := by
        cases upper <;> simp <;> linarith [hδ₂ k]
      rw [criticalHilbertThresholdRamp_zero (hδ₀ k) he]
      exact mul_nonneg (by positivity) (criticalHilbertSech_mem x).1
    · refine (criticalHilbertThresholdRamp_le_one _ _ _).trans ?_
      have hh : t/2 < criticalHilbertSech x := lt_of_not_ge hx
      have ht' : (2/t)* (t/2) = 1 := by field_simp
      rw [← ht']
      exact mul_le_mul_of_nonneg_left hh.le (by positivity)
  · exact criticalHilbertSech_integrable.integrableOn.const_mul _
  · filter_upwards [criticalHilbertSech_threshold_null t] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [criticalHilbertThresholdStep,if_neg (not_lt_of_ge h.le)]
      apply tendsto_const_nhds.congr'
      filter_upwards [hδ.eventually (gt_mem_nhds (sub_pos.mpr h))] with k hk
      symm
      change F k x = 0
      apply criticalHilbertThresholdRamp_zero (hδ₀ k)
      cases upper <;> simp <;> linarith
    · rw [criticalHilbertThresholdStep,if_pos h]
      apply tendsto_const_nhds.congr'
      filter_upwards [hδ.eventually (gt_mem_nhds (sub_pos.mpr h))] with k hk
      symm
      change F k x = 1
      apply criticalHilbertThresholdRamp_one (hδ₀ k)
      cases upper <;> simp <;> linarith

end CornerActualScan
end IsingInAField
