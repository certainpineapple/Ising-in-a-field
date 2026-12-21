import IsingInAField.Activity
import Mathlib.Algebra.Polynomial.Coeff

/-! Coefficients of the uniform-activity cut expansion. -/

namespace IsingInAField

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- The activity polynomial: the coefficient of each monomial is the cut weight
of its set of minus sites. -/
noncomputable def activityPolynomial [CommSemiring R] (edges : Finset (V × V))
    (q : V × V → R) : Polynomial R :=
  activityPartition edges (fun e => Polynomial.C (q e)) (fun _ => Polynomial.X)

/-- Complementing the minus set does not change its cut. -/
theorem cutEdges_compl (edges : Finset (V × V)) (S : Finset V) :
    cutEdges edges Sᶜ = cutEdges edges S := by
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_compl]
  tauto

/-- The cut weight is invariant under global spin reversal. -/
theorem boundaryWeight_compl [CommMonoid R] (edges : Finset (V × V))
    (q : V × V → R) (S : Finset V) :
    boundaryWeight edges q Sᶜ = boundaryWeight edges q S := by
  simp [boundaryWeight, cutEdges_compl]

/-- Expanding the activity partition gives the graph cut polynomial in the paper. -/
theorem activityPolynomial_eq_sum [CommSemiring R] (edges : Finset (V × V))
    (q : V × V → R) :
    activityPolynomial edges q =
      ∑ S ∈ (Finset.univ : Finset V).powerset,
        Polynomial.C (boundaryWeight edges q S) * Polynomial.X ^ S.card := by
  simp [activityPolynomial, activityPartition, boundaryWeight, Finset.prod_pow,
    Polynomial.C_mul]

/-- Coefficients are sums of cut weights over minus sets of the indicated size. -/
theorem activityPolynomial_coeff [CommSemiring R] (edges : Finset (V × V))
    (q : V × V → R) (k : ℕ) :
    (activityPolynomial edges q).coeff k =
      ∑ S ∈ (Finset.univ : Finset V).powerset,
        if k = S.card then boundaryWeight edges q S else 0 := by
  rw [activityPolynomial_eq_sum]
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]

/-- The coefficient sequence is palindromic by complementing minus sets. -/
theorem activityPolynomial_coeff_compl [CommSemiring R] (edges : Finset (V × V))
    (q : V × V → R) (k : ℕ) (hk : k ≤ Fintype.card V) :
    (activityPolynomial edges q).coeff k =
      (activityPolynomial edges q).coeff (Fintype.card V - k) := by
  rw [activityPolynomial_coeff, activityPolynomial_coeff]
  classical
  let U : Finset V := Finset.univ
  apply Finset.sum_bij (fun S _ => Sᶜ)
  · intro S hS
    simp only [U, Finset.mem_powerset, Finset.mem_univ, true_implies]
    exact Finset.subset_univ _
  · intro S hS T hT hST
    simpa using hST
  · intro T hT
    refine ⟨Tᶜ, ?_, ?_⟩
    · simp [U]
    · simp
  · intro S hS
    have hcard := Finset.card_le_univ S
    have heq : k = S.card ↔ Fintype.card V - k = Fintype.card V - S.card := by omega
    simp [boundaryWeight_compl, Finset.card_compl, heq]

/-- The constant and leading coefficients are both one. -/
theorem activityPolynomial_coeff_zero [CommSemiring R] [Nontrivial R]
    (edges : Finset (V × V)) (q : V × V → R) :
    (activityPolynomial edges q).coeff 0 = 1 := by
  rw [activityPolynomial_coeff]
  classical
  rw [Finset.sum_eq_single (∅ : Finset V)]
  · simp [boundaryWeight, cutEdges]
  · intro S hS hne
    have hcard : S.card ≠ 0 := by
      intro h; exact hne (Finset.card_eq_zero.mp h)
    simp [Ne.symm hcard]
  · simp

theorem activityPolynomial_coeff_card [CommSemiring R] [Nontrivial R]
    (edges : Finset (V × V)) (q : V × V → R) :
    (activityPolynomial edges q).coeff (Fintype.card V) = 1 := by
  have h := activityPolynomial_coeff_compl edges q 0 (Nat.zero_le _)
  rw [activityPolynomial_coeff_zero] at h
  simpa using h.symm

end IsingInAField
