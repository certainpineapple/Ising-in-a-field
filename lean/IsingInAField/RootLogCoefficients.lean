import IsingInAField.FormalLogTaylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic

open scoped BigOperators Polynomial

namespace IsingInAField

private noncomputable def rootLogFactor (z : ℂ) : PowerSeries ℂ :=
  1 - z⁻¹ • PowerSeries.X

private theorem constantCoeff_rootLogFactor (z : ℂ) :
    MvPowerSeries.constantCoeff Unit ℂ (rootLogFactor z) = 1 := by
  simp [rootLogFactor, PowerSeries.X]

/-- The positive-degree coefficients of log(1 - x/z). -/
theorem coeff_formalLog_rootFactor (z : ℂ) (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff ℂ n (formalLog (rootLogFactor z)) = -(z⁻¹ ^ n / n) := by
  unfold PowerSeries.coeff
  rw [coeff_formalLog_eq_taylor _ (constantCoeff_rootLogFactor z) _ n (by simp)]
  change PowerSeries.coeff ℂ n (formalLogTaylor (rootLogFactor z) n) = _
  simp only [formalLogTaylor, rootLogFactor, sub_sub_cancel, map_neg, map_sum, smul_pow,
    map_smul, smul_eq_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (n - 1)]
  · rw [show n - 1 + 1 = n by omega, if_pos rfl, div_eq_mul_inv, mul_comm]
  · intro j hj hne
    exact if_neg (by omega)
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem constantCoeff_rootLogProduct (s : Multiset ℂ) :
    MvPowerSeries.constantCoeff Unit ℂ (s.map rootLogFactor).prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [constantCoeff_rootLogFactor, ih]

/-- The root-factor product counts repeated roots with multiplicity. -/
theorem coeff_formalLog_rootProduct (s : Multiset ℂ) (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff ℂ n (formalLog (s.map rootLogFactor).prod) =
      -((s.map (fun z => z⁻¹ ^ n)).sum / n) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, formalLog_mul _
        _ (constantCoeff_rootLogFactor z) (constantCoeff_rootLogProduct s), map_add,
        coeff_formalLog_rootFactor z n hn, ih, Multiset.map_cons, Multiset.sum_cons, add_div]
      ring


private theorem series_X_sub_C_eq_rootFactor {z : ℂ} (hz : z ≠ 0) :
    (PowerSeries.X : PowerSeries ℂ) - PowerSeries.C ℂ z =
      PowerSeries.C ℂ (-z) * rootLogFactor z := by
  rw [rootLogFactor, mul_sub, mul_one, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul,
    neg_mul, mul_inv_cancel₀ hz, map_neg, map_neg, map_one, neg_mul, one_mul]
  abel

private theorem coe_eq_rootLogProduct (P : ℂ[X]) (hP : P.coeff 0 = 1) :
    (↑P : PowerSeries ℂ) = (P.roots.map rootLogFactor).prod := by
  have hz (z : ℂ) (h : z ∈ P.roots) : z ≠ 0 := by
    rintro rfl
    have hr := Polynomial.isRoot_of_mem_roots h
    have hr : P.eval 0 = 0 := hr
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP] at hr
    exact one_ne_zero hr
  let c := P.leadingCoeff * (P.roots.map fun z => -z).prod
  have hfactor : (↑P : PowerSeries ℂ) =
      PowerSeries.C ℂ c * (P.roots.map rootLogFactor).prod := by
    calc
      (↑P : PowerSeries ℂ) =
          Polynomial.coeToPowerSeries.ringHom
            (Polynomial.C P.leadingCoeff * (P.roots.map fun z => Polynomial.X - Polynomial.C z).prod) :=
        congrArg Polynomial.coeToPowerSeries.ringHom
          (Polynomial.eq_prod_roots_of_splits_id (IsAlgClosed.splits P))
      _ = _ := by
        rw [map_mul, map_multiset_prod, Multiset.map_map]
        simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_sub,
          Polynomial.coe_X, Function.comp_apply]
        rw [Multiset.map_congr rfl (fun z hz_mem => series_X_sub_C_eq_rootFactor (hz z hz_mem)),
          Multiset.prod_map_mul, ← mul_assoc]
        congr 1
        simp only [c, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_apply]
  have hconst : c = 1 := by
    have hc := congrArg (PowerSeries.constantCoeff ℂ) hfactor
    rw [Polynomial.constantCoeff_coe, hP, map_mul, PowerSeries.constantCoeff_C] at hc
    change (1 : ℂ) = c * MvPowerSeries.constantCoeff Unit ℂ _ at hc
    rw [constantCoeff_rootLogProduct, mul_one] at hc
    exact hc.symm
  rw [hfactor, hconst, map_one, one_mul]

/-- The positive-degree logarithmic coefficient is the normalized negative
power sum of all roots of the polynomial, with multiplicity. -/
theorem coeff_formalLog_polynomial_roots (P : ℂ[X]) (hP : P.coeff 0 = 1)
    (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff ℂ n (formalLog (↑P : PowerSeries ℂ)) =
      -((P.roots.map (fun z => z⁻¹ ^ n)).sum / n) := by
  rw [coe_eq_rootLogProduct P hP, coeff_formalLog_rootProduct _ n hn]

private theorem norm_invPow_sum_le_card (s : Multiset ℂ)
    (hs : ∀ z ∈ s, 1 ≤ ‖z‖) (n : ℕ) :
    ‖(s.map (fun z => z⁻¹ ^ n)).sum‖ ≤ (s.card : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : ‖a⁻¹ ^ n‖ ≤ 1 := by
        rw [norm_pow, norm_inv]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (hs a (by simp)))
      have htail := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
      exact (norm_add_le _ _).trans (by linarith)

/-- With all roots outside the open unit disk, the coefficient norm is at most
the degree divided by its index. -/
theorem norm_coeff_formalLog_polynomial_le_natDegree_div
    (P : ℂ[X]) (hP : P.coeff 0 = 1) (hroots : ∀ z ∈ P.roots, 1 ≤ ‖z‖)
    (n : ℕ) (hn : 0 < n) :
    ‖PowerSeries.coeff ℂ n (formalLog (↑P : PowerSeries ℂ))‖ ≤ (P.natDegree : ℝ) / n := by
  rw [coeff_formalLog_polynomial_roots P hP n hn, norm_neg, norm_div]
  simp only [Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((norm_invPow_sum_le_card P.roots hroots n).trans (by exact_mod_cast P.card_roots')) (by positivity)
end IsingInAField
