import Mathlib.Analysis.SpecialFunctions.Integrals

open MeasureTheory Set

namespace IsingInAField
namespace CornerActualScan

/-- The finite fractional moment equals the integral of its threshold
count against the derivative of the power function. -/
theorem critical_mode_fractional_layercake {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (hs₀ : ∀ i, 0 ≤ s i) (hs₁ : ∀ i, s i ≤ 1)
    {b : ℝ} (hb : 0 < b) :
    (∑ i, (s i)^b) =
      ∫ t in Ioo (0 : ℝ) 1, ((Finset.univ.filter (fun i => t < s i)).card : ℝ)*(b*t^(b-1)) := by
  classical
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
  have ht : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, t ≠ s i := by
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
    _ = _ := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      apply integral_congr_ae
      filter_upwards [ht] with t ⟨ht,hs⟩
      have hmem (i : ι) : t ∈ Ioc (0 : ℝ) (s i) ↔ t < s i :=
        ⟨fun h => lt_of_le_of_ne h.2 (hs i), fun h => ⟨ht.1,h.le⟩⟩
      simp only [f,Set.indicator_apply,hmem,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem critical_mode_count_measurable {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    Measurable (fun t : ℝ => ((Finset.univ.filter (fun i => t < s i)).card : ℝ)) := by
  classical
  have h (t : ℝ) : ((Finset.univ.filter (fun i => t < s i)).card : ℝ) =
      ∑ i, (Iio (s i)).indicator (fun _ => (1 : ℝ)) t := by
    simp [Set.indicator_apply,← Finset.sum_filter]
  simp_rw [h]
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Iio)

end CornerActualScan
end IsingInAField
