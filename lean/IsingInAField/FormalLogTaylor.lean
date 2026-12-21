import IsingInAField.FormalLogSeries

/-! The logarithm defined by its Euler derivative has the usual formal Taylor
coefficients. Only finitely many powers contribute to each coefficient. -/

open scoped BigOperators

namespace IsingInAField

variable {V K : Type*} [Field K] [CharZero K]

/-- The first n terms of the Taylor series of the logarithm at 1. -/
noncomputable def formalLogTaylor (f : MvPowerSeries V K) (n : ℕ) : MvPowerSeries V K :=
  -(∑ k ∈ Finset.range n, ((k + 1 : ℕ) : K)⁻¹ • (1 - f) ^ (k + 1))

theorem seriesEuler_formalLogTaylor (f : MvPowerSeries V K) (n : ℕ) :
    seriesEuler (formalLogTaylor f n) =
      (∑ k ∈ Finset.range n, (1 - f) ^ k) * seriesEuler f := by
  classical
  rw [formalLogTaylor, map_neg, map_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [map_smul, seriesEuler_pow_succ, ← mul_smul, inv_mul_cancel₀ hk, one_smul,
    map_sub, seriesEuler_one, zero_sub, mul_neg, neg_neg]

omit [CharZero K] in
private theorem geometric_mul (f : MvPowerSeries V K) (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 - f) ^ k) * f = 1 - (1 - f) ^ n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private theorem seriesEuler_logTaylor_error (f : MvPowerSeries V K) (n : ℕ)
    (hf : MvPowerSeries.constantCoeff V K f = 1) :
    seriesEuler (formalLogTaylor f n) =
      seriesEuler (formalLog f) - (1 - f) ^ n * seriesEuler (formalLog f) := by
  simp only [seriesEuler_formalLogTaylor, seriesEuler_formalLog]
  have hInv : f * f⁻¹ = 1 := f.mul_inv_cancel (by rw [hf]; exact one_ne_zero)
  calc
    _ = ((∑ k ∈ Finset.range n, (1 - f) ^ k) * seriesEuler f) * (f * f⁻¹) := by
      rw [hInv, mul_one]
    _ = ((∑ k ∈ Finset.range n, (1 - f) ^ k) * f) * (seriesEuler f * f⁻¹) := by
      ac_rfl
    _ = _ := by rw [geometric_mul, sub_mul, one_mul]

omit [CharZero K] in
private theorem one_le_order_of_constant_zero {f : MvPowerSeries V K}
    (hf : MvPowerSeries.constantCoeff V K f = 0) : (1 : ℕ∞) ≤ f.order := by
  refine MvPowerSeries.nat_le_order ?_
  intro d hd
  have hz : d.degree = 0 := by omega
  rw [(Finsupp.degree_eq_zero_iff d).mp hz, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]

omit [CharZero K] in
private theorem order_pow_of_constant_zero {f : MvPowerSeries V K}
    (hf : MvPowerSeries.constantCoeff V K f = 0) (n : ℕ) :
    (n : ℕ∞) ≤ (f ^ n).order := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    exact (add_le_add ih (one_le_order_of_constant_zero hf)).trans MvPowerSeries.le_order_mul

/-- Coefficients of total degree at most n are already given by the first n
Taylor terms, including the zero constant coefficient. -/
theorem coeff_formalLog_eq_taylor (f : MvPowerSeries V K)
    (hf : MvPowerSeries.constantCoeff V K f = 1) (d : V →₀ ℕ) (n : ℕ)
    (hd : d.degree ≤ n) :
    MvPowerSeries.coeff K d (formalLog f) =
      MvPowerSeries.coeff K d (formalLogTaylor f n) := by
  by_cases hz : d = 0
  · subst d
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, formalLogTaylor, hf]
  · have hdz : (d.degree : K) ≠ 0 := by
      exact_mod_cast fun h => hz ((Finsupp.degree_eq_zero_iff d).mp h)
    have hpow : (n : ℕ∞) ≤ ((1 - f) ^ n).order :=
      order_pow_of_constant_zero (by simp [hf]) n
    have heul : (1 : ℕ∞) ≤ (seriesEuler (formalLog f)).order :=
      one_le_order_of_constant_zero (constantCoeff_seriesEuler _)
    have horder : ((n : ℕ∞) + 1) ≤ ((1 - f) ^ n * seriesEuler (formalLog f)).order :=
      (add_le_add hpow heul).trans MvPowerSeries.le_order_mul
    have hlt : (d.degree : ℕ∞) < (n : ℕ∞) + 1 := by
      exact_mod_cast Nat.lt_succ_of_le hd
    have herr := MvPowerSeries.coeff_of_lt_order (hlt.trans_le horder)
    have h := congrArg (MvPowerSeries.coeff K d) (seriesEuler_logTaylor_error f n hf)
    rw [map_sub, herr, sub_zero, coeff_seriesEuler, coeff_seriesEuler] at h
    exact (mul_left_cancel₀ hdz h).symm

end IsingInAField
