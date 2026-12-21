import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalAverage

open Real Set MeasureTheory
open scoped BigOperators Interval ENNReal

namespace IsingInAField

/-- Jensen's inequality on a real interval gives the midpoint integral bound. -/
theorem midpoint_mul_le_intervalIntegral_of_convex {f : ℝ → ℝ}
    (hc : ConvexOn ℝ univ f) (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (b-a) * f ((a+b)/2) ≤ ∫ x in a..b, f x := by
  have hI : volume (uIoc a b) ≠ 0 := by
    rw [uIoc_of_le hab.le, Real.volume_Ioc]
    exact by simp [hab]
  have hI' : volume (uIoc a b) ≠ ∞ := by rw [uIoc_of_le hab.le, Real.volume_Ioc]; simp
  have hj := hc.map_set_average_le (μ := volume) (t := uIoc a b)
    hf.continuousOn isClosed_univ hI hI' (f := fun x : ℝ => x)
    (by simp) (by rw [uIoc_of_le hab.le]; exact (continuous_id.intervalIntegrable a b).1)
    (by rw [uIoc_of_le hab.le]; exact (hf.intervalIntegrable a b).1)
  change f (⨍ x in a..b, x) ≤ ⨍ x in a..b, f x at hj
  rw [interval_average_eq_div, interval_average_eq_div, integral_id] at hj
  have hm : (b^2-a^2)/2/(b-a) = (a+b)/2 := by
    field_simp [sub_ne_zero.mpr hab.ne']; ring
  rw [hm] at hj
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (sub_pos.mpr hab)).mp hj)

noncomputable def oddCountLogKernel (x : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-x))

theorem hasDerivAt_oddCountLogKernel (x : ℝ) :
    HasDerivAt oddCountLogKernel (-(Real.exp (-x)) / (1 + Real.exp (-x))) x := by
  have h := ((hasDerivAt_id x).neg.exp.const_add 1).log (by positivity)
  simpa [oddCountLogKernel, mul_comm] using h

theorem continuous_oddCountLogKernel : Continuous oddCountLogKernel :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_oddCountLogKernel x).continuousAt

theorem convexOn_oddCountLogKernel : ConvexOn ℝ univ oddCountLogKernel := by
  apply MonotoneOn.convexOn_of_deriv convex_univ continuous_oddCountLogKernel.continuousOn
  · exact fun x _ => (hasDerivAt_oddCountLogKernel x).differentiableAt.differentiableWithinAt
  · intro x _ y _ hxy
    rw [(hasDerivAt_oddCountLogKernel x).deriv, (hasDerivAt_oddCountLogKernel y).deriv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := Real.exp_le_exp.mpr (neg_le_neg hxy)
    linarith

theorem oddCountLogKernel_nonneg (x : ℝ) : 0 ≤ oddCountLogKernel x :=
  Real.log_nonneg (by linarith [Real.exp_pos (-x)])

theorem integrableOn_oddCountLogKernel : IntegrableOn oddCountLogKernel (Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_neg_Ioi 0).mono' continuous_oddCountLogKernel.aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (oddCountLogKernel_nonneg x)]
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by positivity)
  dsimp [oddCountLogKernel]
  linarith

/-- The first N odd mesh points are the midpoints of disjoint intervals
of length 2t inside the positive half-line. -/
theorem oddCountLogKernel_sum_le_integral (N : ℕ) {t : ℝ} (ht : 0 < t) :
    (2*t) * (∑ i ∈ Finset.range N, oddCountLogKernel ((2*(i : ℝ)+1)*t)) ≤
      ∫ x in Ioi (0 : ℝ), oddCountLogKernel x := by
  have hpartial : ∀ n : ℕ, (2*t) * (∑ i ∈ Finset.range n, oddCountLogKernel ((2*(i : ℝ)+1)*t)) ≤
      ∫ x in (0 : ℝ)..(2*(n : ℝ)*t), oddCountLogKernel x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hb : 2*(n : ℝ)*t < 2*((n : ℝ)+1)*t := by linarith
      have hm := midpoint_mul_le_intervalIntegral_of_convex convexOn_oddCountLogKernel
        continuous_oddCountLogKernel hb
      rw [show 2*((n : ℝ)+1)*t - 2*(n : ℝ)*t = 2*t by ring,
        show (2*(n : ℝ)*t + 2*((n : ℝ)+1)*t)/2 = (2*(n : ℝ)+1)*t by ring] at hm
      rw [Finset.sum_range_succ, mul_add, Nat.cast_succ,
        ← intervalIntegral.integral_add_adjacent_intervals
          (continuous_oddCountLogKernel.intervalIntegrable 0 (2*(n : ℝ)*t))
          (continuous_oddCountLogKernel.intervalIntegrable (2*(n : ℝ)*t) (2*((n : ℝ)+1)*t))]
      exact add_le_add ih hm
  refine (hpartial N).trans ?_
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*(N : ℝ)*t)]
  exact setIntegral_mono_set integrableOn_oddCountLogKernel
    (Filter.Eventually.of_forall oddCountLogKernel_nonneg)
    (Filter.Eventually.of_forall (fun _ hx => hx.1))

end IsingInAField
