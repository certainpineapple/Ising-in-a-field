import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Formal logarithms of multivariate series with constant term one. -/

open scoped BigOperators

namespace IsingInAField

variable {V K : Type*} [Field K]

/-- The Euler operator multiplies the coefficient of a monomial by its total degree. -/
noncomputable def seriesEuler : MvPowerSeries V K →ₗ[K] MvPowerSeries V K where
  toFun f := fun d => (d.degree : K) * MvPowerSeries.coeff K d f
  map_add' f g := by
    apply MvPowerSeries.ext
    intro d
    change (d.degree : K) * (f d + g d) = (d.degree : K) * f d + (d.degree : K) * g d
    exact mul_add _ _ _
  map_smul' r f := by
    apply MvPowerSeries.ext
    intro d
    simp [MvPowerSeries.coeff_apply, smul_eq_mul, mul_left_comm]

@[simp] theorem coeff_seriesEuler (d : V →₀ ℕ) (f : MvPowerSeries V K) :
    MvPowerSeries.coeff K d (seriesEuler f) =
      (d.degree : K) * MvPowerSeries.coeff K d f := rfl

@[simp] theorem constantCoeff_seriesEuler (f : MvPowerSeries V K) :
    MvPowerSeries.constantCoeff V K (seriesEuler f) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesEuler]
  simp

theorem seriesEuler_mul (f g : MvPowerSeries V K) :
    seriesEuler (f * g) = seriesEuler f * g + f * seriesEuler g := by
  classical
  apply MvPowerSeries.ext
  intro d
  simp only [map_add, coeff_seriesEuler, MvPowerSeries.coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hdeg : p.1.degree + p.2.degree = d.degree := by
    rw [← Finsupp.degree_add, Finset.mem_antidiagonal.mp hp]
  rw [← hdeg, Nat.cast_add]
  ring

@[simp] theorem seriesEuler_one : seriesEuler (1 : MvPowerSeries V K) = 0 := by
  classical
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d = 0
  · subst d
    simp
  · simp [MvPowerSeries.coeff_one, hd]

/-- The normalized logarithm is the zero-constant primitive of the logarithmic
derivative under the Euler operator. Its Taylor coefficients are identified below. -/
noncomputable def formalLog (f : MvPowerSeries V K) : MvPowerSeries V K :=
  fun d => MvPowerSeries.coeff K d (seriesEuler f * f⁻¹) / (d.degree : K)

theorem coeff_formalLog (f : MvPowerSeries V K) (d : V →₀ ℕ) :
    MvPowerSeries.coeff K d (formalLog f) =
      MvPowerSeries.coeff K d (seriesEuler f * f⁻¹) / (d.degree : K) := rfl

@[simp] theorem constantCoeff_formalLog (f : MvPowerSeries V K) :
    MvPowerSeries.constantCoeff V K (formalLog f) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalLog]
  simp

variable [CharZero K]

theorem seriesEuler_formalLog (f : MvPowerSeries V K) :
    seriesEuler (formalLog f) = seriesEuler f * f⁻¹ := by
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d = 0
  · subst d
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · have hd' : (d.degree : K) ≠ 0 := by
      exact_mod_cast fun h => hd ((Finsupp.degree_eq_zero_iff d).mp h)
    rw [coeff_seriesEuler, coeff_formalLog, mul_div_cancel₀ _ hd']

theorem eq_of_seriesEuler_eq {f g : MvPowerSeries V K}
    (hc : MvPowerSeries.constantCoeff V K f = MvPowerSeries.constantCoeff V K g)
    (he : seriesEuler f = seriesEuler g) : f = g := by
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d = 0
  · subst d
    simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  · have hd' : (d.degree : K) ≠ 0 := by
      exact_mod_cast fun h => hd ((Finsupp.degree_eq_zero_iff d).mp h)
    apply mul_left_cancel₀ hd'
    simpa only [coeff_seriesEuler] using congrArg (MvPowerSeries.coeff K d) he

/-- The formal logarithm turns a product of series of constant coefficient one
into a sum. -/
theorem formalLog_mul (f g : MvPowerSeries V K)
    (hf : MvPowerSeries.constantCoeff V K f = 1)
    (hg : MvPowerSeries.constantCoeff V K g = 1) :
    formalLog (f * g) = formalLog f + formalLog g := by
  apply eq_of_seriesEuler_eq
  · simp
  · simp only [map_add, seriesEuler_formalLog, seriesEuler_mul,
      MvPowerSeries.mul_inv_rev, add_mul]
    calc
      _ = (seriesEuler f * f⁻¹) * (g * g⁻¹) +
          (seriesEuler g * g⁻¹) * (f * f⁻¹) := by ac_rfl
      _ = _ := by
        rw [g.mul_inv_cancel (by rw [hg]; exact one_ne_zero),
          f.mul_inv_cancel (by rw [hf]; exact one_ne_zero), mul_one, mul_one]

omit [CharZero K] in
theorem seriesEuler_pow_succ (f : MvPowerSeries V K) (n : ℕ) :
    seriesEuler (f ^ (n + 1)) = ((n + 1 : ℕ) : K) • (f ^ n * seriesEuler f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : f ^ n * seriesEuler f * f = f ^ (n + 1) * seriesEuler f := by
      rw [pow_succ]
      ac_rfl
    calc
      _ = ((n + 1 : ℕ) : K) • (f ^ (n + 1) * seriesEuler f) +
            f ^ (n + 1) * seriesEuler f := by
        rw [pow_succ f (n + 1), seriesEuler_mul, ih, smul_mul_assoc, hpow]
      _ = _ := by rw [Nat.cast_add (n + 1) 1, Nat.cast_one, add_smul, one_smul]

omit [CharZero K] in
@[simp] theorem formalLog_one : formalLog (1 : MvPowerSeries V K) = 0 := by
  apply MvPowerSeries.ext
  intro d
  simp [coeff_formalLog]

/-- The formal logarithm of a quotient of normalized series is the difference. -/
theorem formalLog_mul_inv (f g : MvPowerSeries V K)
    (hf : MvPowerSeries.constantCoeff V K f = 1)
    (hg : MvPowerSeries.constantCoeff V K g = 1) :
    formalLog (f * g⁻¹) = formalLog f - formalLog g := by
  have hgi : MvPowerSeries.constantCoeff V K g⁻¹ = 1 := by simp [hg]
  have hsum := formalLog_mul g g⁻¹ hg hgi
  rw [g.mul_inv_cancel (by rw [hg]; exact one_ne_zero), formalLog_one] at hsum
  have hlogInv : formalLog g⁻¹ = -formalLog g := calc
    _ = -formalLog g + (formalLog g + formalLog g⁻¹) := by
      rw [← add_assoc, neg_add_cancel, zero_add]
    _ = _ := by rw [← hsum, add_zero]
  rw [formalLog_mul f g⁻¹ hf hgi, hlogInv, sub_eq_add_neg]

end IsingInAField
