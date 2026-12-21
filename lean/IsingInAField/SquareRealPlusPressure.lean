import IsingInAField.SquareBoxBondCount
import IsingInAField.PolynomialLogOnDisk
import IsingInAField.PinnedLatticeBoltzmann
import IsingInAField.SquarePlusLogLimit

open Filter Topology
open scoped BigOperators

namespace IsingInAField

/-- Real finite-volume pressure with plus boundary conditions. -/
noncomputable def squarePlusRealPressure (K h : ℝ) (L : ℕ) : ℝ :=
  Real.log (plusBoundaryPartition (squareBox L) K h) / (L : ℝ) ^ 2

/-- The bulk all-plus term plus the real part of the anchored log series. -/
noncomputable def squarePlusRealPressureLimit (K h : ℝ) : ℝ :=
  2 * K + h + (∑' n : ℕ, squareAnchoredLogCoeff (Real.exp (-2 * K) : ℂ) n *
    (Real.exp (-2 * h) : ℂ) ^ n).re

private theorem realActivity_pos (U : Finset LatticeVertex) (K h : ℝ) :
    0 < squareActivityPartition U (Real.exp (-2 * K)) (fun _ => Real.exp (-2 * h)) := by
  rw [squareActivityPartition_eq_cut_sum]
  apply Finset.sum_pos
  · intro S _
    exact mul_pos (pow_pos (Real.exp_pos _) _) (Finset.prod_pos fun _ _ => Real.exp_pos _)
  · exact ⟨∅, Finset.empty_mem_powerset _⟩

private theorem complexActivity_eq_real (U : Finset LatticeVertex) (K h : ℝ) :
    squareActivityPartition U (Real.exp (-2 * K) : ℂ) (fun _ => (Real.exp (-2 * h) : ℂ)) =
      Complex.ofReal (squareActivityPartition U (Real.exp (-2 * K)) (fun _ => Real.exp (-2 * h))) := by
  simp [squareActivityPartition_eq_cut_sum]

private theorem activityPoint_norm_lt_one {h : ℝ} (hh : 0 < h) :
    ‖(Real.exp (-2 * h) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
  linarith

/-- The real plus pressure is the all-plus energy density plus the real part
of the normalized finite-volume log series. -/
theorem squarePlusRealPressure_eq_series (K h : ℝ) (hK : 0 ≤ K) (hh : 0 < h)
    (L : ℕ) (hL : 0 < L) :
    squarePlusRealPressure K h L =
      (2 * K + h + 2 * K / (L : ℝ)) +
        (∑' n : ℕ, squarePlusLogCoeff K L n * (Real.exp (-2 * h) : ℂ) ^ n).re := by
  let X : ℂ := Real.exp (-2 * h)
  let U := squareBox (L : ℤ)
  let c (n : ℕ) := PowerSeries.coeff ℂ n
    (formalLog (squareUniformActivitySeries U (Real.exp (-2 * K) : ℂ)))
  have hlog : (∑' n : ℕ, c n * X ^ n).re =
      Real.log (squareActivityPartition U (Real.exp (-2 * K)) (fun _ => Real.exp (-2 * h))) := by
    have hs := re_tsum_formalLog_squareUniformActivity_eq_log_norm U K hK
      (activityPoint_norm_lt_one hh)
    rw [complexActivity_eq_real, Complex.norm_real, Real.norm_of_nonneg (realActivity_pos U K h).le] at hs
    exact hs
  have hsum : (∑' n : ℕ, squarePlusLogCoeff K L n * X ^ n).re =
      (∑' n : ℕ, c n * X ^ n).re / (L : ℝ) ^ 2 := by
    have he : (∑' n : ℕ, squarePlusLogCoeff K L n * X ^ n) =
        (∑' n : ℕ, c n * X ^ n) / (L : ℂ) ^ 2 := by
      rw [← tsum_div_const]
      apply tsum_congr
      intro n
      change (c n / (L : ℂ) ^ 2) * X ^ n = c n * X ^ n / (L : ℂ) ^ 2
      simp only [div_eq_mul_inv]
      ac_rfl
    have hcast : Complex.ofReal ((L : ℝ) ^ 2) = (L : ℂ) ^ 2 := by push_cast; rfl
    rw [he, ← hcast, Complex.div_ofReal_re]
  change Real.log (plusBoundaryPartition U K h) / (L : ℝ)^2 = _
  rw [plusBoundary_eq_activity, Real.log_mul (Real.exp_ne_zero _) (realActivity_pos U K h).ne',
    Real.log_exp, hsum, hlog]
  have hb := squareBox_squareEdges_card (L : ℤ) (by exact_mod_cast hL)
  change (squareEdges U).card = _ at hb
  have hc : U.card = L ^ 2 := squareBox_card_nat L
  rw [hb, hc]
  push_cast
  have hLn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

/-- The actual real plus pressure converges to the anchored-series pressure. -/
theorem tendsto_squarePlusRealPressure (K h : ℝ) (hK : 0 ≤ K) (hh : 0 < h) :
    Tendsto (squarePlusRealPressure K h) atTop (𝓝 (squarePlusRealPressureLimit K h)) := by
  let X : ℂ := Real.exp (-2 * h)
  have hx : ‖X‖ < 1 := activityPoint_norm_lt_one hh
  have hmem : X ∈ Metric.closedBall (0 : ℂ) ‖X‖ := by simp
  have hs := (squarePlusLogSeries_limit K hK (norm_nonneg X) hx).2.tendsto_at hmem
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hs
  have hbulk : Tendsto (fun L : ℕ => 2 * K + h + (2 * K) / (L : ℝ)) atTop
      (𝓝 (2 * K + h)) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (2 * K)).const_add (2 * K + h)
  have htot := hbulk.add hre
  apply htot.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  exact (squarePlusRealPressure_eq_series K h hK hh L hL).symm

end IsingInAField
