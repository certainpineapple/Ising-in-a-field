import IsingInAField.RootLogCoefficients
import IsingInAField.UniformActivityLog
import IsingInAField.LeeYangFinite

open scoped BigOperators Polynomial

namespace IsingInAField

/-- The ordinary polynomial obtained by assigning the same activity variable
to every vertex of the plus-boundary square lattice. -/
noncomputable def squareUniformActivityPolynomial (U : Finset LatticeVertex) (q : ℂ) : ℂ[X] :=
  MvPolynomial.pUnitAlgEquiv ℂ
    (MvPolynomial.rename (fun _ : LatticeVertex => ())
      (multivariateActivityPolynomial (squareEdges U) Prod.fst Prod.snd (fun _ => q) U))

theorem coe_squareUniformActivityPolynomial (U : Finset LatticeVertex) (q : ℂ) :
    (↑(squareUniformActivityPolynomial U q) : PowerSeries ℂ) = squareUniformActivitySeries U q :=
  MvPolynomial.toMvPowerSeries_pUnitAlgEquiv.symm

theorem squareUniformActivityPolynomial_eq_sum (U : Finset LatticeVertex) (q : ℂ) :
    squareUniformActivityPolynomial U q =
      ∑ S ∈ U.powerset, Polynomial.C (boundaryWeight (squareEdges U) (fun _ => q) S) *
        Polynomial.X ^ S.card := by
  simp only [squareUniformActivityPolynomial, multivariateActivityPolynomial_eq_sum, map_sum,
    map_mul, map_prod, MvPolynomial.rename_C, MvPolynomial.rename_X, MvPolynomial.pUnitAlgEquiv_apply,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, indexedBoundaryWeight_prod_eq_boundaryWeight,
    Finset.prod_const]

theorem eval_squareUniformActivityPolynomial (U : Finset LatticeVertex) (q x : ℂ) :
    (squareUniformActivityPolynomial U q).eval x = squareActivityPartition U q (fun _ => x) := by
  simp only [squareUniformActivityPolynomial_eq_sum, squareActivityPartition, Finset.prod_const,
    Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

@[simp] theorem coeff_zero_squareUniformActivityPolynomial (U : Finset LatticeVertex) (q : ℂ) :
    (squareUniformActivityPolynomial U q).coeff 0 = 1 := by
  rw [← Polynomial.constantCoeff_coe, coe_squareUniformActivityPolynomial]
  exact constantCoeff_squareUniformActivitySeries U q

theorem natDegree_squareUniformActivityPolynomial_le (U : Finset LatticeVertex) (q : ℂ) :
    (squareUniformActivityPolynomial U q).natDegree ≤ U.card := by
  rw [squareUniformActivityPolynomial_eq_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S hS
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by
    rw [Polynomial.natDegree_X_pow]
    exact Finset.card_le_card (Finset.mem_powerset.mp hS))

theorem norm_coeff_squareUniformActivityLog_per_site_le
    (U : Finset LatticeVertex) (hU : U.Nonempty) (K : ℝ) (hK : 0 ≤ K)
    (n : ℕ) (hn : 0 < n) :
    ‖PowerSeries.coeff ℂ n (formalLog (squareUniformActivitySeries U (Real.exp (-2 * K) : ℂ))) /
        (U.card : ℂ)‖ ≤ 1 / (n : ℝ) := by
  let q : ℂ := Real.exp (-2 * K)
  let P := squareUniformActivityPolynomial U q
  have hP : P.coeff 0 = 1 := coeff_zero_squareUniformActivityPolynomial U q
  have hroots (z : ℂ) (hz : z ∈ P.roots) : 1 ≤ ‖z‖ := by
    apply le_of_not_gt
    intro hzn
    have hzero : P.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
    rw [show P = squareUniformActivityPolynomial U q from rfl, eval_squareUniformActivityPolynomial] at hzero
    exact (squareActivityPartition_ne_zero_of_unit_disk U K hK (fun _ => z) (fun _ _ => hzn)) hzero
  have hbound := norm_coeff_formalLog_polynomial_le_natDegree_div P hP hroots n hn
  have hd : (P.natDegree : ℝ) ≤ U.card := by
    exact_mod_cast natDegree_squareUniformActivityPolynomial_le U q
  have hc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  change ‖PowerSeries.coeff ℂ n (formalLog (squareUniformActivitySeries U q)) / (U.card : ℂ)‖ ≤ _
  rw [← coe_squareUniformActivityPolynomial, norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((U.card : ℝ) / n) / U.card := div_le_div_of_nonneg_right
      (hbound.trans (div_le_div_of_nonneg_right hd (by positivity))) hc.le
    _ = _ := by field_simp; ring

end IsingInAField
