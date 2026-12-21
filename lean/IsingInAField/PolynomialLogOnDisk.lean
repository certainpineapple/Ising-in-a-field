import IsingInAField.SquareUniformLogBound
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open scoped BigOperators Polynomial

namespace IsingInAField

/-- The sum of logarithms of the normalized linear factors, counting roots
with multiplicity. -/
noncomputable def polynomialRootLog (P : ℂ[X]) (x : ℂ) : ℂ :=
  (P.roots.map fun z => Complex.log (1 - x / z)).sum

private theorem norm_div_lt_one_of_root (x z : ℂ) (hx : ‖x‖ < 1) (hz : 1 ≤ ‖z‖) :
    ‖x / z‖ < 1 := by
  rw [norm_div, div_lt_one (zero_lt_one.trans_le hz)]
  exact hx.trans_le hz

private theorem hasSum_rootLogPowers (s : Multiset ℂ) (x : ℂ) (hx : ‖x‖ < 1)
    (hs : ∀ z ∈ s, 1 ≤ ‖z‖) :
    HasSum (fun n : ℕ => -((s.map (fun z => z⁻¹ ^ n)).sum / n) * x ^ n)
      (s.map fun z => Complex.log (1 - x / z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  | cons z s ih =>
    have hz := norm_div_lt_one_of_root x z hx (hs z (Multiset.mem_cons_self _ _))
    have htail := ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    have hhead := (Complex.hasSum_taylorSeries_neg_log hz).neg
    rw [neg_neg] at hhead
    rw [Multiset.map_cons, Multiset.sum_cons]
    convert hhead.add htail using 1
    funext n
    rw [Multiset.map_cons, Multiset.sum_cons, div_pow, div_eq_mul_inv (x ^ n),
      ← inv_pow, add_div]
    ring

/-- The formal logarithm of a normalized polynomial sums on the open unit
disk to the logarithm obtained by adding the normalized root-factor branches. -/
theorem hasSum_formalLog_polynomial_on_disk (P : ℂ[X]) (hP : P.coeff 0 = 1)
    (hroots : ∀ z ∈ P.roots, 1 ≤ ‖z‖) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => PowerSeries.coeff ℂ n (formalLog (↑P : PowerSeries ℂ)) * x ^ n)
      (polynomialRootLog P x) := by
  convert hasSum_rootLogPowers P.roots x hx hroots using 1
  funext n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [PowerSeries.coeff, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [coeff_formalLog_polynomial_roots P hP n hn]

@[simp] theorem polynomialRootLog_zero (P : ℂ[X]) : polynomialRootLog P 0 = 0 := by
  simp [polynomialRootLog]

private theorem eval_eq_normalized_rootProd (P : ℂ[X]) (hP : P.coeff 0 = 1) (x : ℂ) :
    P.eval x = (P.roots.map fun z => 1 - x / z).prod := by
  have hfac (y : ℂ) : P.eval y = P.leadingCoeff * (P.roots.map fun z => y - z).prod := by
    conv_lhs => rw [Polynomial.eq_prod_roots_of_splits_id (IsAlgClosed.splits P)]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hc : P.leadingCoeff * (P.roots.map fun z => -z).prod = 1 := by
    simpa [← Polynomial.coeff_zero_eq_eval_zero, hP] using (hfac 0).symm
  rw [hfac x]
  have heq (z : ℂ) (hz : z ∈ P.roots) : x - z = (-z) * (1 - x / z) := by
    have hne : z ≠ 0 := by
      rintro rfl
      have h : P.eval 0 = 0 := Polynomial.isRoot_of_mem_roots hz
      rw [← Polynomial.coeff_zero_eq_eval_zero, hP] at h
      exact one_ne_zero h
    field_simp
    ring
  rw [Multiset.map_congr rfl heq, Multiset.prod_map_mul, ← mul_assoc, hc, one_mul]

private theorem exp_rootLog_sum (s : Multiset ℂ) (x : ℂ) (hx : ‖x‖ < 1)
    (hs : ∀ z ∈ s, 1 ≤ ‖z‖) :
    Complex.exp (s.map fun z => Complex.log (1 - x / z)).sum =
      (s.map fun z => 1 - x / z).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := norm_div_lt_one_of_root x z hx (hs z (Multiset.mem_cons_self _ _))
    have hne : 1 - x / z ≠ 0 := by
      intro h
      have h1 : x / z = 1 := (sub_eq_zero.mp h).symm
      rw [h1, norm_one] at hz
      exact (lt_irrefl _ hz)
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.exp_add, Complex.exp_log hne,
      ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw)), Multiset.map_cons, Multiset.prod_cons]

/-- Exponentiating the branch normalized at zero recovers the polynomial. -/
theorem exp_polynomialRootLog (P : ℂ[X]) (hP : P.coeff 0 = 1)
    (hroots : ∀ z ∈ P.roots, 1 ≤ ‖z‖) {x : ℂ} (hx : ‖x‖ < 1) :
    Complex.exp (polynomialRootLog P x) = P.eval x := by
  rw [polynomialRootLog, exp_rootLog_sum P.roots x hx hroots, ← eval_eq_normalized_rootProd P hP]

/-- The real part of this branch is the logarithm of the modulus. -/
theorem re_polynomialRootLog_eq_log_norm_eval (P : ℂ[X]) (hP : P.coeff 0 = 1)
    (hroots : ∀ z ∈ P.roots, 1 ≤ ‖z‖) {x : ℂ} (hx : ‖x‖ < 1) :
    (polynomialRootLog P x).re = Real.log ‖P.eval x‖ := by
  rw [← exp_polynomialRootLog P hP hroots hx, Complex.norm_exp, Real.log_exp]

private theorem squareUniformActivityPolynomial_root_norm (U : Finset LatticeVertex)
    (K : ℝ) (hK : 0 ≤ K) {z : ℂ}
    (hz : z ∈ (squareUniformActivityPolynomial U (Real.exp (-2 * K) : ℂ)).roots) :
    1 ≤ ‖z‖ := by
  apply le_of_not_gt
  intro h
  have hp : (squareUniformActivityPolynomial U (Real.exp (-2 * K) : ℂ)).eval z = 0 :=
    Polynomial.isRoot_of_mem_roots hz
  rw [eval_squareUniformActivityPolynomial] at hp
  exact (squareActivityPartition_ne_zero_of_unit_disk U K hK (fun _ => z) (fun _ _ => h)) hp

/-- The actual logarithm branch at zero for the square-lattice plus activity
polynomial has the formal logarithm as its convergent series. -/
theorem hasSum_formalLog_squareUniformActivity_on_disk (U : Finset LatticeVertex)
    (K : ℝ) (hK : 0 ≤ K) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ =>
      PowerSeries.coeff ℂ n
        (formalLog (squareUniformActivitySeries U (Real.exp (-2 * K) : ℂ))) * x ^ n)
      (polynomialRootLog (squareUniformActivityPolynomial U (Real.exp (-2 * K) : ℂ)) x) := by
  rw [← coe_squareUniformActivityPolynomial]
  exact hasSum_formalLog_polynomial_on_disk _
    (coeff_zero_squareUniformActivityPolynomial _ _)
    (fun _ => squareUniformActivityPolynomial_root_norm U K hK) hx

/-- The real part of the logarithmic series gives the logarithm of the
modulus of the square-lattice activity partition function. -/
theorem re_tsum_formalLog_squareUniformActivity_eq_log_norm (U : Finset LatticeVertex)
    (K : ℝ) (hK : 0 ≤ K) {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, PowerSeries.coeff ℂ n
      (formalLog (squareUniformActivitySeries U (Real.exp (-2 * K) : ℂ))) * x ^ n).re =
      Real.log ‖squareActivityPartition U (Real.exp (-2 * K) : ℂ) (fun _ => x)‖ := by
  rw [(hasSum_formalLog_squareUniformActivity_on_disk U K hK hx).tsum_eq,
    ← eval_squareUniformActivityPolynomial]
  exact re_polynomialRootLog_eq_log_norm_eval _
    (coeff_zero_squareUniformActivityPolynomial _ _)
    (fun _ => squareUniformActivityPolynomial_root_norm U K hK) hx
end IsingInAField
