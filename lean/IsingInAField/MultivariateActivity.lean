import IsingInAField.IndexedActivity
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees

open scoped BigOperators

namespace IsingInAField

/-- The finite-volume activity expansion as a multivariate polynomial. -/
noncomputable def multivariateActivityPolynomial {E V R : Type*} [DecidableEq V]
    [CommSemiring R] (edges : Finset E) (source target : E → V) (q : E → R)
    (U : Finset V) : MvPolynomial V R :=
  indexedActivityPartition edges source target (fun e => MvPolynomial.C (q e)) U
    (fun v => MvPolynomial.X v)

/-- Evaluating the polynomial at site activities gives the indexed partition sum. -/
theorem eval_multivariateActivityPolynomial {E V R : Type*} [DecidableEq V]
    [CommSemiring R] (edges : Finset E) (source target : E → V) (q : E → R)
    (U : Finset V) (x : V → R) :
    MvPolynomial.eval x (multivariateActivityPolynomial edges source target q U) =
      indexedActivityPartition edges source target q U x := by
  classical
  simp [multivariateActivityPolynomial, indexedActivityPartition, indexedBoundaryWeight, indexedCutEdges, MvPolynomial.eval]

/-- The coefficient of a subset monomial is its cut weight. -/
theorem multivariateActivityPolynomial_eq_sum {E V R : Type*} [DecidableEq V]
    [CommSemiring R] (edges : Finset E) (source target : E → V) (q : E → R)
    (U : Finset V) :
    multivariateActivityPolynomial edges source target q U =
      ∑ S ∈ U.powerset, MvPolynomial.C (indexedBoundaryWeight edges source target q S) *
        ∏ v ∈ S, MvPolynomial.X v := by
  simp [multivariateActivityPolynomial, indexedActivityPartition, indexedBoundaryWeight]

/-- Each site activity has degree at most one in the multivariate expansion. -/
theorem degreeOf_multivariateActivityPolynomial_le_one {E V R : Type*} [DecidableEq V]
    [CommSemiring R] [Nontrivial R] (edges : Finset E) (source target : E → V)
    (q : E → R) (U : Finset V) (v : V) :
    (multivariateActivityPolynomial edges source target q U).degreeOf v ≤ 1 := by
  rw [multivariateActivityPolynomial_eq_sum]
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le_iff.mpr ?_)
  intro S _
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le v S (fun w => MvPolynomial.X w : V → MvPolynomial V R)).trans ?_
  simp only [MvPolynomial.degreeOf_X]
  by_cases hv : v ∈ S <;> simp [hv]

end IsingInAField
