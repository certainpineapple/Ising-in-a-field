import IsingInAField.CriticalHilbertThresholdRamp

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalHilbertThresholdCount (n : ℕ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => t < criticalHilbertEigenvalue n i)).card

noncomputable def criticalHilbertThresholdDensity (t : ℝ) : ℝ :=
  (1/Real.pi^2) * ∫ x : ℝ in Ioi 0, criticalHilbertThresholdStep t (criticalHilbertSech x)

/-- Normalized counts of the actual Hilbert singular values converge
at every strictly positive threshold. -/
theorem criticalHilbertThresholdCount_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (criticalHilbertThresholdCount n t : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (criticalHilbertThresholdDensity t)) := by
  classical
  let δ (k : ℕ) := t/((k : ℝ)+2)
  let ramp (upper : Bool) (k : ℕ) := criticalHilbertThresholdRamp (if upper then t-δ k else t) (δ k)
  let S (g : ℝ → ℝ) (n : ℕ) := (∑ i, g (criticalHilbertEigenvalue n i))/Real.log (n : ℝ)
  let I (g : ℝ → ℝ) := (1/Real.pi^2)*∫ x : ℝ in Ioi 0, g (criticalHilbertSech x)
  have hδ (k : ℕ) : 0 < δ k := by unfold δ; positivity
  have hδ₂ (k : ℕ) : δ k ≤ t/2 :=
    div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith [show 0 ≤ (k : ℝ) by positivity])
  have hr (upper : Bool) (k : ℕ) : Tendsto (S (ramp upper k)) atTop (𝓝 (I (ramp upper k))) := by
    apply criticalHilbertEigenvalue_continuous_away_zero (δ := t/2) (by positivity)
      (criticalHilbertThresholdRamp_continuous _ _).continuousOn
    intro s hs
    apply criticalHilbertThresholdRamp_zero (hδ k)
    cases upper <;> simp <;> linarith [hδ₂ k,hs.2]
  have hI (upper : Bool) :
      Tendsto (fun k => I (ramp upper k)) atTop (𝓝 (criticalHilbertThresholdDensity t)) :=
    (criticalHilbertThresholdRamp_integrals ht upper).const_mul _
  have hS (n : ℕ) : S (criticalHilbertThresholdStep t) n =
      (criticalHilbertThresholdCount n t : ℝ)/Real.log (n : ℝ) := by
    unfold S criticalHilbertThresholdStep criticalHilbertThresholdCount
    rw [← Finset.sum_filter]
    simp
  simp_rw [← hS]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hkL,hkU⟩ : ∃ k : ℕ, dist (I (ramp false k)) (criticalHilbertThresholdDensity t) < ε/2 ∧
      dist (I (ramp true k)) (criticalHilbertThresholdDensity t) < ε/2 := by
    exact ((Metric.tendsto_nhds.mp (hI false) _ (by positivity)).and
      (Metric.tendsto_nhds.mp (hI true) _ (by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.mp (hr false k) (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (hr true k) (ε/2) (by positivity),
    eventually_ge_atTop (2 : ℕ)] with n hl hu hn
  have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hl' : S (ramp false k) n ≤ S (criticalHilbertThresholdStep t) n :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (criticalHilbertThresholdRamp_sandwich (hδ k) (s := criticalHilbertEigenvalue n i)).1) hnlog.le
  have hu' : S (criticalHilbertThresholdStep t) n ≤ S (ramp true k) n :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (criticalHilbertThresholdRamp_sandwich (hδ k) (s := criticalHilbertEigenvalue n i)).2) hnlog.le
  rw [Real.dist_eq,abs_lt]
  rw [Real.dist_eq,abs_lt] at hl hu hkL hkU
  exact ⟨by linarith [hl.1,hkL.1],by linarith [hu.2,hkU.2]⟩

end CornerActualScan
end IsingInAField
