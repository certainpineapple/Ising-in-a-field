import IsingInAField.CriticalModeLayerCake
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalModeCount {ι : Type*} [Fintype ι] (s : ι → ℝ) (t : ℝ) : ℝ :=
  (Finset.univ.filter (fun i => t < s i)).card

private theorem critical_mode_count_abs_le_card {J : Type*} [Fintype J] (u : J → ℝ) (t : ℝ) :
    |criticalModeCount u t| ≤ (Fintype.card J : ℝ) := by
  rw [criticalModeCount,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.card_filter_le Finset.univ (fun i => t < u i)).trans_eq Finset.card_univ

set_option maxHeartbeats 800000 in
/-- Pointwise normalized tail-count agreement, with a common small-threshold
power bound, implies normalized agreement for every higher moment. -/
theorem critical_mode_moment_difference
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    (s : ∀ n, ι n → ℝ) (v : ∀ n, κ n → ℝ)
    (hs : ∀ n i, s n i ∈ Icc (0 : ℝ) 1) (hv : ∀ n i, v n i ∈ Icc (0 : ℝ) 1)
    (g : ℕ → ℝ) {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hab : a < b)
    (hlim : ∀ t ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => (criticalModeCount (s n) t-criticalModeCount (v n) t)/g n)
        atTop (𝓝 0))
    (hdom : ∀ᶠ n in atTop, ∀ t ∈ Ioo (0 : ℝ) 1,
      |(criticalModeCount (s n) t-criticalModeCount (v n) t)/g n| ≤ C*t^(-a)) :
    Tendsto (fun n => ((∑ i, (s n i)^b) - ∑ i, (v n i)^b)/g n) atTop (𝓝 0) := by
  let f (n : ℕ) (t : ℝ) :=
    ((criticalModeCount (s n) t-criticalModeCount (v n) t)/g n)*(b*t^(b-1))
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let E (t : ℝ) := C*b*t^(b-a-1)
  have hb : 0 < b := ha.trans_lt hab
  have hE : Integrable E μ := by
    unfold E μ
    have hint := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b-a-1)
      (a := 0) (b := 1)).const_mul (C*b)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).mono_set Ioo_subset_Ioc_self
  have hmeas (n : ℕ) : Measurable (f n) :=
    (((critical_mode_count_measurable (s n)).sub (critical_mode_count_measurable (v n))).div
      measurable_const).mul (measurable_const.mul (measurable_id.pow_const _))
  have hell : ∀ᵐ t ∂μ, Tendsto (fun n => f n t) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    simpa [f] using (hlim t ht).mul_const (b*t^(b-1))
  have hevent : ∀ᶠ n in atTop, ∀ᵐ t ∂μ, ‖f n t‖ ≤ E t := by
    filter_upwards [hdom] with n hn
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    unfold f E
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hb.le (Real.rpow_nonneg ht.1.le _))]
    calc
      _ ≤ (C*t^(-a))*(b*t^(b-1)) :=
        mul_le_mul_of_nonneg_right (hn t ht) (mul_nonneg hb.le (Real.rpow_nonneg ht.1.le _))
      _ = _ := by rw [show b-a-1 = -a+(b-1) by ring,Real.rpow_add ht.1]; ring
  have H := tendsto_integral_filter_of_dominated_convergence E
    (Filter.Eventually.of_forall (fun n => (hmeas n).aestronglyMeasurable)) hevent hE hell
  simp only [integral_zero] at H
  convert H using 1
  ext n
  rw [critical_mode_fractional_layercake (s n) (fun i => (hs n i).1) (fun i => (hs n i).2) hb,
    critical_mode_fractional_layercake (v n) (fun i => (hv n i).1) (fun i => (hv n i).2) hb]
  have hint (w : ℝ → ℝ) (hw : Measurable w) (hbnd : ∀ t, |w t| ≤ Fintype.card (ι n) + Fintype.card (κ n)) :
      Integrable (fun t => w t*(b*t^(b-1))) μ := by
    have hK : Integrable (fun t : ℝ => ((Fintype.card (ι n) : ℝ)+Fintype.card (κ n))*(b*t^(b-1))) μ := by
      have ht := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b-1)
        (a := 0) (b := 1)).const_mul (((Fintype.card (ι n) : ℝ)+Fintype.card (κ n))*b)
      have hu := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ht).mono_set Ioo_subset_Ioc_self
      change IntegrableOn _ (Ioo 0 1) volume
      have heq (t : ℝ) : ((Fintype.card (ι n) : ℝ)+Fintype.card (κ n))*(b*t^(b-1)) =
          ((Fintype.card (ι n) : ℝ)+Fintype.card (κ n))*b*t^(b-1) := by ring
      simpa only [heq] using hu
    apply hK.mono' ((hw.mul (measurable_const.mul (measurable_id.pow_const _))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    simp only [id_eq]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hb.le (Real.rpow_nonneg ht.1.le _))]
    exact mul_le_mul_of_nonneg_right (hbnd t) (mul_nonneg hb.le (Real.rpow_nonneg ht.1.le _))
  have hsI := hint (criticalModeCount (s n)) (critical_mode_count_measurable (s n))
    (fun t => le_trans (critical_mode_count_abs_le_card (J := ι n) (s n) t) (by linarith [show (0 : ℝ) ≤ Fintype.card (κ n) by positivity]))
  have hvI := hint (criticalModeCount (v n)) (critical_mode_count_measurable (v n))
    (fun t => le_trans (critical_mode_count_abs_le_card (J := κ n) (v n) t) (by linarith [show (0 : ℝ) ≤ Fintype.card (ι n) by positivity]))
  change ((∫ t, criticalModeCount (s n) t*(b*t^(b-1)) ∂μ) -
      ∫ t, criticalModeCount (v n) t*(b*t^(b-1)) ∂μ)/g n = ∫ t, f n t ∂μ
  rw [← integral_sub hsI hvI,div_eq_mul_inv,← integral_mul_const]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  unfold f criticalModeCount
  ring

end CornerActualScan
end IsingInAField
