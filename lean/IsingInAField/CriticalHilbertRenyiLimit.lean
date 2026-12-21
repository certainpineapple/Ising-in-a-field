import IsingInAField.CriticalHilbertThresholdRamp
import IsingInAField.CriticalHilbertSmallTail
import IsingInAField.CriticalRenyiCornerConstant
import IsingInAField.CriticalRenyiModeContinuity

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace IsingInAField
namespace CornerActualScan

private theorem criticalHilbertRenyi_cutoff_integral {α : ℝ} (hα : 0 < α) :
    Tendsto (fun k : ℕ => ∫ x : ℝ in Ioi 0,
      criticalHilbertThresholdRamp (1/((k : ℝ)+2)) (1/((k : ℝ)+2)) (criticalHilbertSech x) *
        criticalCrossRenyi α (criticalHilbertSech x)) atTop
      (𝓝 (∫ x : ℝ in Ioi 0, criticalCrossRenyi α (criticalHilbertSech x))) := by
  let δ (k : ℕ) := 1/((k : ℝ)+2)
  let F (k : ℕ) (x : ℝ) := criticalHilbertThresholdRamp (δ k) (δ k) (criticalHilbertSech x) *
        criticalCrossRenyi α (criticalHilbertSech x)
  let b := 2*min α 1
  let C := |(1-α)⁻¹| * (1+α)
  have hb : 0 < b := mul_pos (by norm_num) (lt_min hα zero_lt_one)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hc : Continuous criticalHilbertSech :=
    continuous_const.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  change Tendsto (fun k => ∫ x, F k x ∂volume.restrict (Ioi 0)) _ _
  apply tendsto_integral_filter_of_dominated_convergence (fun x => C*Real.exp (-b*x))
  · exact Eventually.of_forall fun k =>
      (((criticalHilbertThresholdRamp_continuous _ _).comp hc).mul
        ((criticalCrossRenyi_continuous hα).comp hc)).aestronglyMeasurable
  · exact Eventually.of_forall fun k => (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
      change ‖F k x‖ ≤ _
      unfold F
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (criticalHilbertThresholdRamp_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (criticalHilbertThresholdRamp_le_one _ _ _)).trans
        (by simpa [C,b,criticalHilbertSech,neg_mul] using criticalCrossRenyi_sech_abs_le hα (le_of_lt hx)))
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul C
  · apply ae_of_all
    intro x
    have hs : 0 < criticalHilbertSech x := one_div_pos.mpr (Real.cosh_pos x)
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ.eventually (gt_mem_nhds (half_pos hs))] with k hk
    have hd : 0 < δ k := by unfold δ; positivity
    have hw := criticalHilbertThresholdRamp_one hd (t := δ k) (s := criticalHilbertSech x)
      (by linarith)
    simp [F,hw]

/-- A single actual finite Hilbert corner contributes the coefficient
(1+1/α)/24 to the logarithmic Rényi entropy. -/
theorem criticalHilbertRenyi_single_corner_limit {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1) :
    Tendsto (fun n : ℕ => (∑ i, criticalCrossRenyi α (criticalHilbertEigenvalue n i)) /
      Real.log (n : ℝ)) atTop (𝓝 ((1+1/α)/24)) := by
  let δ (k : ℕ) := 1/((k : ℝ)+2)
  let f (k : ℕ) (s : ℝ) := criticalHilbertThresholdRamp (δ k) (δ k) s * criticalCrossRenyi α s
  let b := 2*min α 1
  let C := |(1-α)⁻¹| * (1+α)
  let K := (8/Real.pi)^(b/2)*(1/Real.log 2+1/((b/2)*(Real.log 2)^2))
  let S (g : ℝ → ℝ) (n : ℕ) :=
    (∑ i, g (criticalHilbertEigenvalue n i))/Real.log (n : ℝ)
  let I (g : ℝ → ℝ) := (1/Real.pi^2)*∫ x : ℝ in Ioi 0, g (criticalHilbertSech x)
  have hb : 0 < b := mul_pos (by norm_num) (lt_min hα zero_lt_one)
  have hδ (k : ℕ) : 0 < δ k := by unfold δ; positivity
  have hδ₁ (k : ℕ) : 2*δ k ≤ 1 := by
    unfold δ
    rw [mul_one_div,div_le_one (by positivity)]
    linarith [show 0 ≤ (k : ℝ) by positivity]
  have hfinite (k : ℕ) : Tendsto (S (f k)) atTop (𝓝 (I (f k))) := by
    apply criticalHilbertEigenvalue_continuous_away_zero (hδ k)
      (((criticalHilbertThresholdRamp_continuous _ _).mul (criticalCrossRenyi_continuous hα)).continuousOn)
    intro s hs
    simp [f,criticalHilbertThresholdRamp_zero (hδ k) hs.2]
  have hI : Tendsto (fun k => I (f k)) atTop (𝓝 ((1+1/α)/24)) := by
    rw [← criticalRenyi_single_corner_constant hα hα₁]
    exact (criticalHilbertRenyi_cutoff_integral hα).const_mul _
  have hu : Tendsto (fun k => (2*C*K)*(2*δ k)^(b/2)) atTop (𝓝 0) := by
    have hδz : Tendsto δ atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      exact tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
    have hh := ((Real.continuous_rpow_const (by positivity : 0 ≤ b/2)).tendsto (0:ℝ)).comp
      (by simpa using hδz.const_mul (2 : ℝ))
    simpa [δ,Real.zero_rpow (by positivity : 0 < b/2).ne'] using hh.const_mul (2*C*K)
  change Tendsto (S (criticalCrossRenyi α)) atTop _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk,hk'⟩ : ∃ k, dist (I (f k)) ((1+1/α)/24) < ε/3 ∧
      (2*C*K)*(2*δ k)^(b/2) < ε/3 :=
    ((Metric.tendsto_nhds.mp hI _ (by positivity)).and
      (hu.eventually (gt_mem_nhds (by positivity : 0 < ε/3)))).exists
  filter_upwards [Metric.tendsto_nhds.mp (hfinite k) (ε/3) (by positivity),
    eventually_ge_atTop (2 : ℕ)] with n hn hn'
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn'
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hl₂ : Real.log (2*(n : ℝ))/Real.log (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hl,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) hnR]
  have he (s : ℝ) (hs : 0 ≤ s) :
      |criticalCrossRenyi α s-f k s| ≤
        if s ≤ 2*δ k then C*s^b else 0 := by
    by_cases h : s ≤ 2*δ k
    · rw [if_pos h]
      have hw₀ := criticalHilbertThresholdRamp_nonneg (δ k) (δ k) s
      have hw₁ := criticalHilbertThresholdRamp_le_one (δ k) (δ k) s
      unfold f
      rw [show criticalCrossRenyi α s - criticalHilbertThresholdRamp (δ k) (δ k) s *
        criticalCrossRenyi α s = (1-criticalHilbertThresholdRamp (δ k) (δ k) s)*criticalCrossRenyi α s by ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr hw₁)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
        (criticalCrossRenyi_rpow_bound hα hs (h.trans (hδ₁ k)))
    · rw [if_neg h]
      have hw := criticalHilbertThresholdRamp_one (hδ k) (t := δ k) (s := s) (by linarith)
      simp [f,hw]
  have hdiff : dist (S (criticalCrossRenyi α) n) (S (f k) n) ≤ (2*C*K)*(2*δ k)^(b/2) := by
    rw [Real.dist_eq]
    unfold S
    rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hl]
    have hc : 0 ≤ C := by unfold C; exact mul_nonneg (abs_nonneg _) (by linarith)
    have hK : 0 ≤ K := by unfold K; positivity
    calc
      _ ≤ (∑ i : Fin n, if criticalHilbertEigenvalue n i ≤ 2*δ k then
          C*(criticalHilbertEigenvalue n i)^b else 0)/Real.log (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hl.le
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          he _ (criticalHilbertEigenvalue_mem n i).1)
      _ = C*(∑ i ∈ Finset.univ.filter (fun i : Fin n => criticalHilbertEigenvalue n i ≤ 2*δ k),
          (criticalHilbertEigenvalue n i)^b)/Real.log (n : ℝ) := by
        rw [Finset.mul_sum,Finset.sum_filter]
      _ ≤ (C*((2*δ k)^(b/2)*(K*Real.log (2*n))))/Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (criticalHilbertEigenvalue_small_rpow hb (by positivity)
            (show n ≠ 0 by omega)) hc) hl.le
      _ = (C*K*(2*δ k)^(b/2))*(Real.log (2*n)/Real.log (n : ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hl₂ (by positivity)).trans_eq (by ring)
  change dist (S (f k) n) (I (f k)) < ε/3 at hn
  calc
    _ ≤ dist (S (criticalCrossRenyi α) n) (S (f k) n) + dist (S (f k) n) ((1+1/α)/24) :=
      dist_triangle _ _ _
    _ ≤ dist (S (criticalCrossRenyi α) n) (S (f k) n) +
        (dist (S (f k) n) (I (f k)) + dist (I (f k)) ((1+1/α)/24)) :=
      add_le_add_left (dist_triangle _ _ _) _
    _ < ε := by linarith

end CornerActualScan
end IsingInAField
