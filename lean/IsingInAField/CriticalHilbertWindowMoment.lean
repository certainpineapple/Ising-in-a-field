import IsingInAField.CriticalHilbertCycleSpan

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace IsingInAField
namespace CornerActualScan

/-- The cyclic product in the actual logarithmic integration coordinates. -/
noncomputable def criticalHilbertFiniteCycle {m : ℕ} (z : Fin (m+1) → ℝ) : ℝ :=
  (∏ i : Fin m, criticalHilbertConvolutionKernel (z i.succ - z i.castSucc)) *
    criticalHilbertConvolutionKernel (z 0-z (Fin.last m))

theorem criticalHilbertFiniteCycle_continuous (m : ℕ) :
    Continuous (@criticalHilbertFiniteCycle m) := by
  unfold criticalHilbertFiniteCycle
  exact (continuous_finset_prod _ fun i _ =>
      criticalHilbertConvolutionKernel_continuous.comp
        ((continuous_apply i.succ).sub (continuous_apply i.castSucc))).mul
    (criticalHilbertConvolutionKernel_continuous.comp
      ((continuous_apply 0).sub (continuous_apply (Fin.last m))))

theorem criticalHilbertFiniteCycle_cumulative {m : ℕ} (t : ℝ) (v : Fin m → ℝ) :
    criticalHilbertFiniteCycle (criticalHilbertCumulative (m+1) (Fin.cons t v)) =
      criticalHilbertCycleDensity v := by
  unfold criticalHilbertFiniteCycle criticalHilbertCycleDensity
  simp_rw [criticalHilbertCumulative_cons,add_sub_add_left_eq_sub,
    criticalHilbertCycleOffset_succ,criticalHilbertCycleOffset_zero,
    criticalHilbertCycleOffset_last,zero_sub]

/-- The finite continuum trace moment in logarithmic variables. -/
noncomputable def criticalHilbertWindowMoment (m : ℕ) (T : ℝ) : ℝ :=
  ∫ z : Fin (m+1) → ℝ in Set.univ.pi (fun _ => Icc 0 T), criticalHilbertFiniteCycle z

theorem criticalHilbertWindowMoment_eq_span (m : ℕ) (T : ℝ) :
    criticalHilbertWindowMoment m T =
      ∫ v : Fin m → ℝ, max 0 (T-criticalHilbertCycleSpan v) * criticalHilbertCycleDensity v := by
  let V := Set.univ.pi (fun _ : Fin (m+1) => Icc (0 : ℝ) T)
  let f := V.indicator (@criticalHilbertFiniteCycle m)
  let A := criticalHilbertCumulative (m+1)
  have hVc : IsCompact V := isCompact_univ_pi fun _ => isCompact_Icc
  have hf : Integrable f :=
    ((criticalHilbertFiniteCycle_continuous m).continuousOn.integrableOn_compact hVc).integrable_indicator
      hVc.isClosed.measurableSet
  have hA : MeasurePreserving A volume volume := criticalHilbertCumulative_measurePreserving _
  let E := ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (m+1) => (volume : Measure ℝ)) 0).symm)
  have hg : Integrable (fun p : ℝ × (Fin m → ℝ) => f (A (Fin.cons p.1 p.2)))
      ((volume : Measure ℝ).prod volume) := by
    have hfA := (hA.integrable_comp hf.aestronglyMeasurable).mpr hf
    have hfA' : Integrable (f ∘ A) (Measure.pi fun _ : Fin (m+1) => (volume : Measure ℝ)) := by
      simpa only [← volume_pi] using hfA
    have hh := (E.integrable_comp hfA'.aestronglyMeasurable).mpr hfA'
    simpa [volume_pi,Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv,Fin.insertNth_zero] using hh
  calc
    _ = ∫ z, f z := (integral_indicator hVc.isClosed.measurableSet).symm
    _ = ∫ z, f (A z) := by
      have hh := integral_map hA.measurable.aemeasurable
        (hA.map_eq.symm ▸ hf.aestronglyMeasurable)
      rw [hA.map_eq] at hh
      exact hh
    _ = ∫ p : ℝ × (Fin m → ℝ), f (A (Fin.cons p.1 p.2)) := by
      have hh := E.integral_comp' (fun z => f (A z))
      symm
      simpa [volume_pi,Measure.volume_eq_prod _ _,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Fin.insertNth_zero] using hh
    _ = ∫ v : Fin m → ℝ, ∫ t : ℝ, f (A (Fin.cons t v)) := by
      rw [Measure.volume_eq_prod _ _]
      exact integral_prod_symm _ hg
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ ?_)
      intro v
      let S := {t : ℝ | ∀ i : Fin (m+1), A (Fin.cons t v) i ∈ Icc 0 T}
      have hS : MeasurableSet S := by
        have h : S = (fun t : ℝ => A (Fin.cons t v)) ⁻¹' V := by
          ext t
          simp only [S,V,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies]
        rw [h]
        exact ((LinearMap.continuous_on_pi A).measurable.comp
          (measurable_pi_lambda _ fun i => by cases i using Fin.cases <;> simp <;> exact measurable_id)) hVc.isClosed.measurableSet
      have hpoint (t : ℝ) : f (A (Fin.cons t v)) = S.indicator (fun _ => criticalHilbertCycleDensity v) t := by
        have h : A (Fin.cons t v) ∈ V ↔ t ∈ S := by simp only [S,V,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies]
        simp [f,Set.indicator,h,A,criticalHilbertFiniteCycle_cumulative]
      simp_rw [hpoint]
      rw [integral_indicator hS,setIntegral_const,smul_eq_mul,measureReal_def,
        criticalHilbertCycleSpan_window v T]

/-- Every normalized continuum window moment converges to its full
anchored kernel integral. -/
theorem criticalHilbertWindowMoment_normalized (m : ℕ) :
    Tendsto (fun T : ℝ => criticalHilbertWindowMoment m T / T) atTop
      (𝓝 (∫ v : Fin m → ℝ, criticalHilbertCycleDensity v)) := by
  have h := criticalHilbertCycleDensity_weighted_limit m (@criticalHilbertCycleSpan m)
    (criticalHilbertCycleSpan_continuous m).measurable criticalHilbertCycleSpan_nonneg
  convert h using 1
  funext T
  rw [criticalHilbertWindowMoment_eq_span]
  simp_rw [div_eq_mul_inv]
  rw [← integral_mul_const]
  apply integral_congr_ae (ae_of_all _ fun _ => by ring)

end CornerActualScan
end IsingInAField
