import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace IsingInAField

/-- The literal integer choice in the overlap argument; no spectral assumptions
beyond the two explicit scalar bounds are used here. -/
theorem criticalOverlapCeiling_lower {D L A gap : ℝ}
    (hD : 3 ≤ D) (hL : 1 ≤ L)
    (hA : A ≤ Real.pi / (8 * L)) (hgap : Real.pi / (5 * L) ≤ gap) :
    let j := ⌈24 * L * Real.log D⌉₊
    (D ^ 11)⁻¹ ≤ Real.exp (-(j : ℝ) * A) -
      D ^ 2 * Real.exp (-(j : ℝ) * gap) := by
  dsimp only
  let x := 24 * L * Real.log D
  let j := ⌈x⌉₊
  change (D ^ 11)⁻¹ ≤ Real.exp (-(j : ℝ) * A) -
    D ^ 2 * Real.exp (-(j : ℝ) * gap)
  have hDp : 0 < D := by linarith
  have hLp : 0 < L := by linarith
  have hl : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hjl : x ≤ (j : ℝ) := Nat.le_ceil x
  have hju : (j : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hp := Real.pi_pos
  have hp1 := Real.pi_lt_d2
  have hp2 := Real.pi_gt_d2
  have hb := Real.log_two_gt_d9
  have h8 : 0 < 8 * L := by positivity
  have h5 : 0 < 5 * L := by positivity
  have hbase1 : (x + 1) * (Real.pi / (8 * L)) =
      3 * Real.pi * Real.log D + Real.pi / (8 * L) := by
    dsimp [x]
    field_simp
    <;> ring
  have hbase2 : x * (Real.pi / (5 * L)) = (24 * Real.pi / 5) * Real.log D := by
    dsimp [x]
    field_simp
    <;> ring
  have hpi8 : Real.pi / (8 * L) ≤ Real.pi / 8 := by
    apply (div_le_iff₀ h8).2
    nlinarith [mul_nonneg hp.le (show 0 ≤ L - 1 by linarith)]
  have ha1 : (j : ℝ) * A ≤ 10 * Real.log D + Real.log 2 := calc
    _ ≤ (j : ℝ) * (Real.pi / (8 * L)) := mul_le_mul_of_nonneg_left hA hj
    _ ≤ (x + 1) * (Real.pi / (8 * L)) := mul_le_mul_of_nonneg_right hju (by positivity)
    _ = _ := hbase1
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ 10 - 3 * Real.pi by linarith) hl]
  have ha2 : 15 * Real.log D ≤ (j : ℝ) * gap := calc
    _ ≤ (24 * Real.pi / 5) * Real.log D := by
      exact mul_le_mul_of_nonneg_right (by linarith) hl
    _ = _ := hbase2.symm
    _ ≤ (j : ℝ) * (Real.pi / (5 * L)) := mul_le_mul_of_nonneg_right hjl (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap hj
  have hpow (n : ℕ) : Real.exp (-(n : ℝ) * Real.log D) = (D ^ n)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hDp]
  have he1 : (D ^ 10)⁻¹ * (2 : ℝ)⁻¹ ≤ Real.exp (-(j : ℝ) * A) := by
    calc
      _ = Real.exp (-(10 : ℝ) * Real.log D + -Real.log 2) := by
        rw [Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        congr 1
        exact hpow 10 |>.symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-(j : ℝ) * gap) ≤ (D ^ 15)⁻¹ := by
    rw [← hpow 15]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hpoly : (D ^ 11)⁻¹ ≤ (D ^ 10)⁻¹ * (2 : ℝ)⁻¹ - D ^ 2 * (D ^ 15)⁻¹ := by
    apply le_of_mul_le_mul_right _ (pow_pos hDp 13)
    rw [show (D ^ 11)⁻¹ * D ^ 13 = D ^ 2 by (field_simp [hDp.ne'] <;> ring),
      show ((D ^ 10)⁻¹ * (2 : ℝ)⁻¹ - D ^ 2 * (D ^ 15)⁻¹) * D ^ 13 =
        D ^ 3 / 2 - 1 by (field_simp [hDp.ne'] <;> ring)]
    have hsq : 9 ≤ D^2 := by nlinarith [mul_nonneg (show 0 ≤ D-3 by linarith) (show 0 ≤ D+3 by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ D-3 by linarith) (sq_nonneg D)]
  exact hpoly.trans (sub_le_sub he1 (mul_le_mul_of_nonneg_left he2 (sq_nonneg D)))

end IsingInAField
