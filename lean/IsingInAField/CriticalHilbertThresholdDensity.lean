import IsingInAField.CriticalHilbertThresholdLimit

open Filter MeasureTheory Set
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalHilbertThresholdEndpoint (t : ℝ) : ℝ :=
  let a := max 1 (1/t)
  Real.log (a+Real.sqrt (a^2-1))

theorem criticalHilbertThresholdEndpoint_nonneg (t : ℝ) :
    0 ≤ criticalHilbertThresholdEndpoint t := by
  unfold criticalHilbertThresholdEndpoint
  apply Real.log_nonneg
  exact (le_max_left _ _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

private theorem criticalHilbertThresholdEndpoint_cosh (t : ℝ) :
    Real.cosh (criticalHilbertThresholdEndpoint t) = max 1 (1/t) := by
  let a := max 1 (1/t)
  let b := Real.sqrt (a^2-1)
  have ha : 1 ≤ a := le_max_left _ _
  have hp : 0 < a+b := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le ha) (Real.sqrt_nonneg _)
  have hsq : b^2 = a^2-1 := Real.sq_sqrt (by nlinarith)
  have hi : (a+b)⁻¹ = a-b := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  change Real.cosh (Real.log (a+b)) = a
  rw [Real.cosh_eq,Real.exp_neg,Real.exp_log hp,hi]
  ring

theorem criticalHilbertThresholdDensity_eq {t : ℝ} (ht : 0 < t) :
    criticalHilbertThresholdDensity t = (1/Real.pi^2)*criticalHilbertThresholdEndpoint t := by
  let T := criticalHilbertThresholdEndpoint t
  have he (x : ℝ) (hx : 0 < x) :
      t < criticalHilbertSech x ↔ x < T := by
    rw [criticalHilbertSech,lt_div_iff₀ (Real.cosh_pos _)]
    have hT : T ∈ Ici 0 := mem_Ici.mpr (criticalHilbertThresholdEndpoint_nonneg t)
    have hX : x ∈ Ici 0 := mem_Ici.mpr hx.le
    rw [← Real.cosh_strictMonoOn.lt_iff_lt hX hT,criticalHilbertThresholdEndpoint_cosh]
    by_cases ht₁ : t ≤ 1
    · have h : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by simpa using ht₁)
      rw [max_eq_right h,lt_div_iff₀ ht,mul_comm (Real.cosh x)]
    · have h : 1/t ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
      rw [max_eq_left h]
      constructor
      · intro h'
        have hh : t ≤ t*Real.cosh x := le_mul_of_one_le_right ht.le (Real.one_le_cosh x)
        linarith
      · intro h'
        exact False.elim (not_lt_of_ge (Real.one_le_cosh _) h')
  have hf :
      (∫ x : ℝ in Ioi 0, criticalHilbertThresholdStep t (criticalHilbertSech x)) =
        ∫ x : ℝ in Ioi 0, (Iio T).indicator (fun _ => (1 : ℝ)) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change (if t < criticalHilbertSech x then (1:ℝ) else 0) = _
    simp [Set.indicator,he x hx]
  rw [criticalHilbertThresholdDensity,hf,integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,Set.Iio_inter_Ioi,setIntegral_const,
    smul_eq_mul,mul_one,measureReal_def,Real.volume_Ioo,sub_zero,
    ENNReal.toReal_ofReal (criticalHilbertThresholdEndpoint_nonneg t)]

theorem criticalHilbertThresholdDensity_continuousAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt criticalHilbertThresholdDensity t := by
  have ha : ContinuousAt (fun s : ℝ => max 1 (1/s)) t :=
    continuousAt_const.max (continuousAt_const.div continuousAt_id ht.ne')
  have hb : ContinuousAt (fun s : ℝ => Real.sqrt ((max 1 (1/s))^2-1)) t :=
    (Real.continuous_sqrt.continuousAt.comp (ha.pow 2 |>.sub continuousAt_const))
  have harg : 0 < max 1 (1/t) + Real.sqrt ((max 1 (1/t))^2-1) :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hc : ContinuousAt criticalHilbertThresholdEndpoint t := by
    unfold criticalHilbertThresholdEndpoint
    apply (Real.continuousAt_log harg.ne').comp (f := fun s : ℝ =>
      max 1 (1/s) + Real.sqrt ((max 1 (1/s))^2-1))
    exact ha.add hb
  have hh : ContinuousAt (fun s => (1/Real.pi^2)*criticalHilbertThresholdEndpoint s) t :=
    continuousAt_const.mul hc
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact criticalHilbertThresholdDensity_eq hs

end CornerActualScan
end IsingInAField
