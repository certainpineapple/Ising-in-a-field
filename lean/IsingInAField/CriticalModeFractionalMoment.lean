import Mathlib.Analysis.SpecialFunctions.Integrals

open MeasureTheory Set

namespace IsingInAField
namespace CornerActualScan

/-- An upper bound on the number of modes above each threshold
controls all strictly larger positive fractional moments. -/
theorem critical_mode_fractional_moment {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (hs₀ : ∀ i, 0 ≤ s i) (hs₁ : ∀ i, s i ≤ 1)
    {C a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1,
      ((Finset.univ.filter (fun i => t < s i)).card : ℝ) ≤ C*t^(-a)) :
    (∑ i, (s i)^b) ≤ C*b/(b-a) := by
  classical
  have hb : 0 < b := ha.trans_lt hab
  let f (i : ι) := (Ioc (0 : ℝ) (s i)).indicator (fun t => b*t^(b-1))
  have hint (x : ℝ) (hx : 0 ≤ x) :
      IntegrableOn (fun t : ℝ => b*t^(b-1)) (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b-1)).const_mul b)
  have hf (i : ι) : IntegrableOn (f i) (Ioc (0 : ℝ) 1) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr (hint _ (hs₀ i))).integrableOn
  have he (i : ι) : (∫ t in Ioc (0 : ℝ) 1, f i t) = (s i)^b := by
    rw [integral_indicator measurableSet_Ioc]
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right (hs₁ i))]
    rw [← intervalIntegral.integral_of_le (hs₀ i), intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < b-1)),
      show b-1+1=b by ring, Real.zero_rpow hb.ne', sub_zero]
    field_simp
  let g (t : ℝ) := C*b*t^(b-a-1)
  have hg : IntervalIntegrable g volume 0 1 := by
    unfold g
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b-a-1)).const_mul _
  have ht : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, t ≠ s i := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    refine (ae_restrict_mem measurableSet_Ioo).and ?_
    rw [Filter.eventually_all]
    intro i
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa only [not_not] using (measure_singleton (s i) : volume {s i} = 0)
  calc
    _ = ∫ t in Ioc (0 : ℝ) 1, ∑ i, f i t := by
      rw [integral_finset_sum _ (fun i _ => hf i)]
      exact Finset.sum_congr rfl (fun i _ => (he i).symm)
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, g t := by
      apply integral_mono_ae (integrable_finset_sum _ (fun i _ => hf i))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg)
      filter_upwards [ht] with t ⟨ht,hs⟩
      have hmem (i : ι) : t ∈ Ioc (0 : ℝ) (s i) ↔ t < s i :=
        ⟨fun h => lt_of_le_of_ne h.2 (hs i), fun h => ⟨ht.1,h.le⟩⟩
      simp only [f,Set.indicator_apply,hmem,← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
      calc
        _ ≤ (C*t^(-a))*(b*t^(b-1)) := mul_le_mul_of_nonneg_right (hc t ht) (mul_nonneg hb.le (Real.rpow_nonneg ht.1.le _))
        _ = _ := by
          unfold g
          rw [show b-a-1 = -a+(b-1) by ring, Real.rpow_add ht.1]
          ring
    _ = _ := by
      unfold g
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < b-a-1)),
        show b-a-1+1=b-a by ring, Real.one_rpow, Real.zero_rpow (sub_pos.mpr hab).ne', sub_zero]
      ring

end CornerActualScan
end IsingInAField
