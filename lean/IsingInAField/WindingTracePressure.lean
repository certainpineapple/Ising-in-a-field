import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace IsingInAField

/-- The four effective pressures obtained from integer transfer traces.
The constant per-site factor accounts for the common reduced-row scaling. -/
noncomputable def windingTracePressure (w l t : ℕ) (reference : ℝ) : ℝ :=
  reference + Real.log ((t : ℝ) / 128 ^ (w*l)) / (w*l : ℕ)

theorem windingTracePressure_log_ratio (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (reference : ℝ) :
    96 * (windingTracePressure 3 8 a reference + windingTracePressure 6 16 d reference -
      windingTracePressure 3 16 b reference - windingTracePressure 6 8 c reference) =
      Real.log ((a : ℝ)^4*d / ((b : ℝ)^2*c^2)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) hd'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [windingTracePressure, Nat.reduceMul, Nat.cast_ofNat]
  rw [Real.log_div ha'.ne' (by positivity), Real.log_div hd'.ne' (by positivity),
    Real.log_div hb'.ne' (by positivity), Real.log_div hc'.ne' (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  linarith

theorem windingTracePressure_obstruction (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a^4*d < b^2*c^2) (reference : ℝ) :
    windingTracePressure 3 8 a reference + windingTracePressure 6 16 d reference -
      windingTracePressure 3 16 b reference - windingTracePressure 6 8 c reference < 0 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (a : ℝ)^4*d < (b : ℝ)^2*c^2 := by exact_mod_cast h
  have hlog : Real.log ((a : ℝ)^4*d / ((b : ℝ)^2*c^2)) < 0 := by
    apply Real.log_neg (by positivity)
    exact (div_lt_one (by positivity)).2 h'
  rw [← windingTracePressure_log_ratio a b c d ha hb hc hd reference] at hlog
  linarith

theorem windingTracePressure_exp_interval (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hlo : 9973662044 * (b^2*c^2) < 10^10*a^4*d)
    (hhi : 10^10*a^4*d < 9973662045 * (b^2*c^2)) (reference : ℝ) :
    let delta := windingTracePressure 3 8 a reference + windingTracePressure 6 16 d reference -
      windingTracePressure 3 16 b reference - windingTracePressure 6 8 c reference
    9973662044 < (10 : ℝ)^10 * Real.exp (96 * delta) ∧
      (10 : ℝ)^10 * Real.exp (96 * delta) < 9973662045 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  dsimp only
  rw [windingTracePressure_log_ratio a b c d ha hb hc hd,
    Real.exp_log (by positivity), ← mul_div_assoc]
  constructor
  · apply (lt_div_iff₀ (by positivity)).2
    rw [← mul_assoc ((10 : ℝ)^10)]
    exact_mod_cast hlo
  · apply (div_lt_iff₀ (by positivity)).2
    rw [← mul_assoc ((10 : ℝ)^10)]
    exact_mod_cast hhi

end IsingInAField
