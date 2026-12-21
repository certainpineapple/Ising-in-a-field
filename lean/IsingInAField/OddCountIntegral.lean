import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Real Set MeasureTheory

namespace IsingInAField

private noncomputable def softplusTerm (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-((n+1 : ℕ) : ℝ) * (a*x)) / ((n+1 : ℕ) : ℝ)

private theorem softplusTerm_integrable {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (softplusTerm a n) (Ioi (0 : ℝ)) := by
  have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have h := integrableOn_exp_mul_Ioi (a := -((n+1 : ℕ) : ℝ) * a) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hn) ha) 0
  simpa only [softplusTerm, IntegrableOn, mul_assoc, div_eq_mul_inv] using h.mul_const (((n+1 : ℕ) : ℝ)⁻¹)

private theorem integral_softplusTerm {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), softplusTerm a n x = ((1 : ℝ) / (((n+1 : ℕ) : ℝ)^2)) / a := by
  have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  simp only [softplusTerm, ← mul_assoc, integral_div]
  rw [integral_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hn) ha)]
  simp only [mul_zero, exp_zero, neg_mul, div_neg, neg_div, neg_neg]
  rw [div_div, div_div, pow_two]
  congr 1
  ring

private theorem hasSum_softplusTerm {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasSum (fun n => softplusTerm a n x) (-Real.log (1 - Real.exp (-(a*x)))) := by
  have he : |Real.exp (-(a*x))| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos ha hx)
  simpa only [Nat.cast_add, Nat.cast_one, softplusTerm, ← Real.exp_nat_mul, mul_neg, neg_mul] using
    Real.hasSum_pow_div_log_of_abs_lt_one he

/-- The integral of log(1+exp(-x)) on the positive half-line is π²/12.
The identity (1-r)(1+r)=1-r² writes its series as a difference of two
nonnegative logarithmic series, with a summable integral norm bound. -/
theorem integral_log_one_add_exp_neg_Ioi :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + Real.exp (-x)) = Real.pi^2 / 12 := by
  let f := fun (n : ℕ) x => softplusTerm 1 n x - softplusTerm 2 n x
  let Z := fun n : ℕ => (1 : ℝ) / (((n+1 : ℕ) : ℝ)^2)
  have hZ : HasSum Z (Real.pi^2 / 6) := by
    simpa [Z] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hf n : IntegrableOn (f n) (Ioi (0 : ℝ)) :=
    (softplusTerm_integrable (by norm_num) n).sub (softplusTerm_integrable (by norm_num) n)
  have hnorm : Summable (fun n => ∫ x in Ioi (0 : ℝ), ‖f n x‖) := by
    refine (hZ.summable.add (hZ.div_const (2 : ℝ)).summable).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    have h1 := softplusTerm_integrable (a := 1) (by norm_num) n
    have h2 := softplusTerm_integrable (a := 2) (by norm_num) n
    have h := integral_mono (hf n).norm (h1.add h2) (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by unfold softplusTerm; positivity : 0 ≤ softplusTerm 1 n x),
        abs_of_nonneg (by unfold softplusTerm; positivity : 0 ≤ softplusTerm 2 n x)] using
          norm_sub_le (softplusTerm 1 n x) (softplusTerm 2 n x))
    change _ ≤ ∫ x in Ioi (0 : ℝ), softplusTerm 1 n x + softplusTerm 2 n x at h
    rwa [integral_add h1 h2, integral_softplusTerm (by norm_num), integral_softplusTerm (by norm_num),
      div_one] at h
  have hs : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      (∑' n, f n x) = Real.log (1 + Real.exp (-x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h := (hasSum_softplusTerm (a := 1) (by norm_num) hx).sub
      (hasSum_softplusTerm (a := 2) (by norm_num) hx)
    rw [h.tsum_eq, one_mul, show Real.exp (-(2*x)) = Real.exp (-x)^2 by
      rw [← Real.exp_nat_mul]; congr 1; norm_num]
    have hr : 0 < 1 - Real.exp (-x) := by
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
    rw [show 1 - Real.exp (-x)^2 = (1 - Real.exp (-x)) * (1 + Real.exp (-x)) by ring,
      Real.log_mul hr.ne' (by positivity : 1 + Real.exp (-x) ≠ 0)]
    ring
  rw [← integral_congr_ae hs, ← integral_tsum_of_summable_integral_norm hf hnorm]
  have hsum := hZ.sub (hZ.div_const (2 : ℝ))
  convert hsum.tsum_eq using 1
  · congr 1
    funext n
    rw [show f n = fun x => softplusTerm 1 n x - softplusTerm 2 n x from rfl, integral_sub
      (softplusTerm_integrable (by norm_num) n) (softplusTerm_integrable (by norm_num) n),
      integral_softplusTerm (by norm_num), integral_softplusTerm (by norm_num), div_one]
  · ring

end IsingInAField
