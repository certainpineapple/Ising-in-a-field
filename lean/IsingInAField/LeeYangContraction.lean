import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The one-vertex contraction used in the Lee–Yang disk argument. -/

namespace IsingInAField

/-- If the quadratic obtained by identifying two spin variables is zero-free
in the open unit disk, contraction to the constant and pair terms preserves
zero-freeness in that disk. -/
theorem leeYang_contraction (a c d : ℂ)
    (hno : ∀ t : ℂ, ‖t‖ < 1 → a + c * t + d * t ^ 2 ≠ 0)
    {v : ℂ} (hv : ‖v‖ < 1) : a + d * v ≠ 0 := by
  have ha : a ≠ 0 := by
    simpa using hno 0 (by simp)
  by_cases hd : d = 0
  · simpa [hd] using ha
  let p : Polynomial ℂ :=
    Polynomial.C a + Polynomial.C c * Polynomial.X +
      Polynomial.C d * Polynomial.X ^ 2
  have hcoeff : p.coeff 2 = d := by
    simp [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
  have hpdeg : 0 < p.degree :=
    (by decide : (0 : WithBot ℕ) < 2).trans_le
      (Polynomial.le_degree_of_ne_zero (by rwa [hcoeff]))
  obtain ⟨r, hrp⟩ := Complex.exists_root hpdeg
  change p.eval r = 0 at hrp
  have hr : a + c * r + d * r ^ 2 = 0 := by
    simpa [p] using hrp
  have hrnorm : 1 ≤ ‖r‖ := le_of_not_gt fun h => hno r h hr
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    exact not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)
      (by simpa only [norm_zero] using hrnorm)
  let s := a / (d * r)
  have hprod : d * r * s = a := by
    dsimp [s]
    field_simp [hd, hr0]
  have hsum : d * (r + s) = -c := by
    apply mul_right_cancel₀ hr0
    calc
      d * (r + s) * r = d * r ^ 2 + d * r * s := by ring
      _ = d * r ^ 2 + a := by rw [hprod]
      _ = -c * r + (a + c * r + d * r ^ 2) := by ring
      _ = -c * r := by rw [hr, add_zero]
  have hs : a + c * s + d * s ^ 2 = 0 := by
    rw [← hprod, show c = -(d * (r + s)) by rw [hsum, neg_neg]]
    ring
  have hsnorm : 1 ≤ ‖s‖ := le_of_not_gt fun h => hno s h hs
  have hnorm : ‖a‖ = ‖d‖ * (‖r‖ * ‖s‖) := by
    rw [← hprod, norm_mul, norm_mul, mul_assoc]
  have h1 : 1 ≤ ‖r‖ * ‖s‖ := by
    simpa using mul_le_mul hrnorm hsnorm zero_le_one (norm_nonneg r)
  have hbound : ‖d‖ ≤ ‖a‖ := by
    rw [hnorm]
    simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg d)
  intro hzero
  have hazeq : a = -(d * v) := by
    calc
      a = a + d * v - d * v := by ring
      _ = -(d * v) := by rw [hzero, zero_sub]
  have hnormv : ‖a‖ ≤ ‖a‖ * ‖v‖ := calc
    ‖a‖ = ‖d‖ * ‖v‖ := by rw [hazeq, norm_neg, norm_mul]
    _ ≤ ‖a‖ * ‖v‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg v)
  exact (not_le_of_gt (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hv)) hnormv

end IsingInAField
