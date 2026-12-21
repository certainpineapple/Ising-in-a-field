import IsingInAField.CriticalHilbertPolynomialLimit

open Filter MeasureTheory Set
open scoped BigOperators Topology Polynomial

namespace IsingInAField
namespace CornerActualScan

private theorem criticalHilbert_weighted_integrableOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 (4/Real.pi))) :
    IntegrableOn (fun x : ℝ => criticalHilbertSech x*g (criticalHilbertSech x)) (Ioi 0) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hg.abs
  have hc : Continuous criticalHilbertSech :=
    continuous_const.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  have hgc : Continuous (fun x => g (criticalHilbertSech x)) :=
    continuous_iff_continuousOn_univ.mpr (hg.comp hc.continuousOn fun x _ => criticalHilbertSech_mem x)
  exact ((criticalHilbertSech_integrable.mul_const (max B 0)).mono'
    (hc.mul hgc).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (criticalHilbertSech_mem x).1]
      exact mul_le_mul_of_nonneg_left
        ((hB (mem_image_of_mem _ (criticalHilbertSech_mem x))).trans (le_max_left _ _))
        (criticalHilbertSech_mem x).1)).integrableOn

/-- The limiting spectral measure tested against a continuous function
which has a continuous quotient by the singular value at zero. -/
theorem criticalHilbertEigenvalue_weighted_continuous {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 (4/Real.pi))) :
    Tendsto (fun n : ℕ =>
      (∑ i, criticalHilbertEigenvalue n i * g (criticalHilbertEigenvalue n i)) /
        Real.log (n : ℝ)) atTop
      (𝓝 ((1/Real.pi^2) * ∫ x : ℝ in Ioi 0, criticalHilbertSech x * g (criticalHilbertSech x))) := by
  let F (g : ℝ → ℝ) (n : ℕ) :=
    (∑ i, criticalHilbertEigenvalue n i*g (criticalHilbertEigenvalue n i))/Real.log (n : ℝ)
  let G (g : ℝ → ℝ) := (1/Real.pi^2) * ∫ x : ℝ in Ioi 0, criticalHilbertSech x*g (criticalHilbertSech x)
  let f₀ : ℝ → ℝ := fun _ => 1
  have hmass : Tendsto (F f₀) atTop (𝓝 (G f₀)) := by
    simpa only [F,G,f₀,mul_one,zero_add,pow_one,criticalHilbertSech] using criticalHilbertEigenvalue_moments 0
  have hg₀ : 0 ≤ G f₀ := by
    unfold G f₀
    simp only [mul_one]
    exact mul_nonneg (by positivity) (integral_nonneg fun t => (criticalHilbertSech_mem t).1)
  let M := G f₀+1
  have hM : 0 < M := by dsimp [M]; linarith
  change Tendsto (F g) atTop (𝓝 (G g))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(4*M)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn _ _ g hg δ hδ
  have hgp (t : ℝ) (ht : t ∈ Icc 0 (4/Real.pi)) : |g t-p.eval t| ≤ δ :=
    (abs_sub_comm _ _).trans_le (hp t ht).le
  have hpoint : ∀ᶠ n : ℕ in atTop, dist (F g n) (F p.eval n) ≤ δ*M := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hmass.eventually (gt_mem_nhds (show G f₀ < M by dsimp [M]; linarith))] with n hn hnM
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    rw [Real.dist_eq]
    calc
      _ = |∑ i, criticalHilbertEigenvalue n i*(g (criticalHilbertEigenvalue n i) -
          p.eval (criticalHilbertEigenvalue n i))|/Real.log (n : ℝ) := by
        unfold F
        rw [← sub_div,abs_div,abs_of_pos hl,← Finset.sum_sub_distrib]
        simp only [mul_sub]
      _ ≤ (∑ i, criticalHilbertEigenvalue n i*δ)/Real.log (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hl.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul,abs_of_nonneg (criticalHilbertEigenvalue_mem n i).1]
        exact mul_le_mul_of_nonneg_left (hgp _ (criticalHilbertEigenvalue_mem n i))
          (criticalHilbertEigenvalue_mem n i).1
      _ = δ*F f₀ n := by unfold F f₀; simp only [mul_one,← Finset.sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnM.le hδ.le
  have hIntegral : dist (G p.eval) (G g) ≤ δ*M := by
    rw [dist_comm,Real.dist_eq]
    have hgi := criticalHilbert_weighted_integrableOn hg
    have hpi := criticalHilbert_weighted_integrableOn (by fun_prop : ContinuousOn p.eval (Icc 0 (4/Real.pi)))
    unfold G
    rw [← mul_sub,← integral_sub hgi hpi,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/Real.pi^2)]
    have hE : |∫ x : ℝ in Ioi 0, (criticalHilbertSech x*g (criticalHilbertSech x) -
        criticalHilbertSech x*p.eval (criticalHilbertSech x))| ≤
        δ * ∫ x : ℝ in Ioi 0, criticalHilbertSech x := by
      rw [← integral_const_mul,← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (criticalHilbertSech_integrable.integrableOn.const_mul δ)
        (ae_of_all _ ?_)
      intro x
      simp only [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (criticalHilbertSech_mem x).1]
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hgp _ (criticalHilbertSech_mem x)) (criticalHilbertSech_mem x).1
    calc
      _ ≤ (1/Real.pi^2)*(δ*∫ x : ℝ in Ioi 0, criticalHilbertSech x) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = δ*G f₀ := by unfold G f₀; simp only [mul_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hδ.le
  have hmid := (Metric.tendsto_nhds.mp (criticalHilbertEigenvalue_polynomial p)) (ε/4) (by positivity)
  filter_upwards [hpoint,hmid] with n hn hc
  change dist (F p.eval n) (G p.eval) < ε/4 at hc
  have hδM : δ*M = ε/4 := by unfold δ; field_simp; ring
  calc
    _ ≤ dist (F g n) (F p.eval n) + dist (F p.eval n) (G g) := dist_triangle _ _ _
    _ ≤ dist (F g n) (F p.eval n) + (dist (F p.eval n) (G p.eval) +
      dist (G p.eval) (G g)) := add_le_add_left (dist_triangle _ _ _) _
    _ ≤ ε/4+(ε/4+ε/4) := by rw [hδM] at hn hIntegral; exact add_le_add hn (add_le_add hc.le hIntegral)
    _ < ε := by linarith

end CornerActualScan
end IsingInAField
