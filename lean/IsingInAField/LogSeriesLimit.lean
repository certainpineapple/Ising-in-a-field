import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology

namespace IsingInAField

/-- Bounded complex coefficients give an absolutely summable series throughout
each closed disk of radius less than one. -/
theorem summable_norm_powerSeries_of_coeff_norm_le
    {a : ℕ → ℂ} {C r : ℝ} (ha : ∀ n, ‖a n‖ ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    {x : ℂ} (hx : ‖x‖ ≤ r) :
    Summable (fun n : ℕ => ‖a n * x ^ n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((summable_geometric_of_lt_one hr hr1).mul_left C)
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg _) hx n) (by positivity)
    ((norm_nonneg (a n)).trans (ha n))

/-- Pointwise coefficient convergence plus a common coefficient bound gives
uniform convergence of the sums on each closed subdisk of the unit disk. -/
theorem tendstoUniformlyOn_powerSeries_of_coeff_tendsto
    {aSeq : ℕ → ℕ → ℂ} {a : ℕ → ℂ} {C r : ℝ}
    (hcoeff : ∀ n, Tendsto (fun L => aSeq L n) atTop (𝓝 (a n)))
    (hbound : ∀ L n, ‖aSeq L n‖ ≤ C) (hr : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn
      (fun L x => ∑' n : ℕ, aSeq L n * x ^ n)
      (fun x => ∑' n : ℕ, a n * x ^ n)
      atTop (Metric.closedBall (0 : ℂ) r) := by
  have ha (n : ℕ) : ‖a n‖ ≤ C :=
    le_of_tendsto (tendsto_norm.comp (hcoeff n)) (Eventually.of_forall fun L => hbound L n)
  let majorant (L n : ℕ) := ‖a n - aSeq L n‖ * r ^ n
  have hmajorant_nonneg (L n : ℕ) : 0 ≤ majorant L n := by
    dsimp [majorant]
    positivity
  have hmajorant (L n : ℕ) : majorant L n ≤ (2 * C) * r ^ n := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr n)
    exact (norm_sub_le _ _).trans (by linarith [ha n, hbound L n])
  have hg := (summable_geometric_of_lt_one hr hr1).mul_left (2 * C)
  have hs (L : ℕ) : Summable (majorant L) :=
    Summable.of_nonneg_of_le (hmajorant_nonneg L) (hmajorant L) hg
  -- Tannery combines convergence of finite sums with a common summable tail.
  have hlimit : Tendsto (fun L => ∑' n, majorant L n) atTop (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (f := majorant) (g := fun _ => (0 : ℝ)) hg
        (fun n => by
          simpa only [majorant, sub_self, norm_zero, zero_mul] using
            (((tendsto_const_nhds (x := a n)).sub (hcoeff n)).norm.mul
              (tendsto_const_nhds (x := r ^ n))))
        (Eventually.of_forall fun L n => by
          rw [Real.norm_of_nonneg (hmajorant_nonneg L n)]
          exact hmajorant L n))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlimit.eventually (gt_mem_nhds hε)] with L hL x hx
  have hxr : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hadd := summable_norm_powerSeries_of_coeff_norm_le ha hr hr1 hxr
  have hseq := summable_norm_powerSeries_of_coeff_norm_le (hbound L) hr hr1 hxr
  have hdiff (n : ℕ) : ‖(a n - aSeq L n) * x ^ n‖ ≤ majorant L n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxr n) (norm_nonneg _)
  have hsdiff : Summable (fun n : ℕ => ‖(a n - aSeq L n) * x ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff (hs L)
  rw [dist_eq_norm, ← hadd.of_norm.tsum_sub hseq.of_norm]
  simp only [← sub_mul]
  exact ((norm_tsum_le_tsum_norm hsdiff).trans (hsdiff.tsum_le_tsum hdiff (hs L))).trans_lt hL

/-- The normalized log coefficients from the finite-volume bound are in
particular uniformly bounded by one, including the zero constant term. -/
theorem norm_logCoeff_le_one_of_inv_index {a : ℕ → ℂ} (hzero : a 0 = 0)
    (hbound : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ 1 / (n : ℝ)) (n : ℕ) :
    ‖a n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hzero]
  · have hcast : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (hbound n hn).trans ((div_le_one (by positivity)).mpr hcast)

/-- The coefficient estimate 1/n and convergence at each index imply
summability and uniform convergence of the logarithmic series inside the unit disk. -/
theorem logSeriesLimit_of_coeff_tendsto
    {aSeq : ℕ → ℕ → ℂ} {a : ℕ → ℂ} {r : ℝ}
    (hcoeff : ∀ n, Tendsto (fun L => aSeq L n) atTop (𝓝 (a n)))
    (hzero : ∀ L, aSeq L 0 = 0)
    (hbound : ∀ L (n : ℕ), 0 < n → ‖aSeq L n‖ ≤ 1 / (n : ℝ))
    (hr : 0 ≤ r) (hr1 : r < 1) :
    (∀ x : ℂ, ‖x‖ ≤ r →
      (∀ L, Summable (fun n : ℕ => ‖aSeq L n * x ^ n‖)) ∧
      Summable (fun n : ℕ => ‖a n * x ^ n‖)) ∧
    TendstoUniformlyOn
      (fun L x => ∑' n : ℕ, aSeq L n * x ^ n)
      (fun x => ∑' n : ℕ, a n * x ^ n)
      atTop (Metric.closedBall (0 : ℂ) r) := by
  have hle (L n : ℕ) : ‖aSeq L n‖ ≤ 1 :=
    norm_logCoeff_le_one_of_inv_index (hzero L) (hbound L) n
  have ha (n : ℕ) : ‖a n‖ ≤ 1 :=
    le_of_tendsto (tendsto_norm.comp (hcoeff n)) (Eventually.of_forall fun L => hle L n)
  exact ⟨fun x hx => ⟨fun L => summable_norm_powerSeries_of_coeff_norm_le (hle L) hr hr1 hx,
    summable_norm_powerSeries_of_coeff_norm_le ha hr hr1 hx⟩,
    tendstoUniformlyOn_powerSeries_of_coeff_tendsto hcoeff hle hr hr1⟩

end IsingInAField
