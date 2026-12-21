import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField

variable {n τ α β K : Type*}
variable [Fintype n] [DecidableEq n] [Fintype τ] [CommRing K]

/-- A matrix assembled from two factors in the off-cut variables and
diagonal cut monomials indexed by the possible cut strings. -/
noncomputable def cutFactoredMatrix (A : Matrix n τ (MvPolynomial β K))
    (B : Matrix τ n (MvPolynomial β K)) (d : τ → α →₀ ℕ) :
    Matrix n n (MvPolynomial (α ⊕ β) K) :=
  Matrix.of fun i j => ∑ s : τ,
    rename Sum.inr (A i s) * monomial ((d s).mapDomain Sum.inl) 1 * rename Sum.inr (B s j)

private theorem cutFactoredMatrix_det_expand (A : Matrix n τ (MvPolynomial β K))
    (B : Matrix τ n (MvPolynomial β K)) (d : τ → α →₀ ℕ) :
    (cutFactoredMatrix A B d).det =
      ∑ p : n → τ, (Matrix.of fun i j =>
        (rename Sum.inr (A i (p i)) * monomial ((d (p i)).mapDomain Sum.inl) 1) *
          rename Sum.inr (B (p i) j)).det := by
  classical
  let row (i : n) (s : τ) : n → MvPolynomial (α ⊕ β) K := fun j =>
    (rename Sum.inr (A i s) * monomial ((d s).mapDomain Sum.inl) 1) * rename Sum.inr (B s j)
  have h := (Matrix.detRowAlternating (n := n) (R := MvPolynomial (α ⊕ β) K)).toMultilinearMap.map_sum row
  have hrow : (fun i => ∑ s : τ, row i s) = cutFactoredMatrix A B d := by
    funext i j
    simp only [Finset.sum_apply, row, cutFactoredMatrix, Matrix.of_apply]
  rw [hrow] at h
  exact h

omit [Fintype n] in
private theorem prod_monomial_one {R : Type*} [CommSemiring R] (s : Finset n)
    (e : n → (α ⊕ β) →₀ ℕ) :
    (∏ i ∈ s, (monomial (e i) (1 : R))) = monomial (∑ i ∈ s, e i) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul, one_mul]

/-- A nonzero determinant coefficient of the factored matrix selects
distinct middle strings, and its cut exponents are exactly the sum of
their occupations. This uses determinant multilinearity over any
commutative ring. -/
theorem cutFactoredMatrix_coeff_det_ne_zero
    (A : Matrix n τ (MvPolynomial β K)) (B : Matrix τ n (MvPolynomial β K))
    (d : τ → α →₀ ℕ) (m : (α ⊕ β) →₀ ℕ)
    (hm : coeff m (cutFactoredMatrix A B d).det ≠ 0) :
    ∃ p : n ↪ τ, ∀ j : α, m (Sum.inl j) = ∑ i : n, d (p i) j := by
  classical
  let term (p : n → τ) : MvPolynomial (α ⊕ β) K :=
    (Matrix.of fun i j => (rename Sum.inr (A i (p i)) *
      monomial ((d (p i)).mapDomain Sum.inl) 1) * rename Sum.inr (B (p i) j)).det
  have hex : ∃ p, coeff m (term p) ≠ 0 := by
    by_contra! h
    rw [cutFactoredMatrix_det_expand, coeff_sum] at hm
    exact hm (Finset.sum_eq_zero fun p _ => h p)
  obtain ⟨p,hp⟩ := hex
  let M : Matrix n n (MvPolynomial β K) := Matrix.of fun i j => B (p i) j
  let N : Matrix n n (MvPolynomial (α ⊕ β) K) := Matrix.of fun i j => rename Sum.inr (B (p i) j)
  let e (i : n) : (α ⊕ β) →₀ ℕ := (d (p i)).mapDomain Sum.inl
  have ht : term p =
      (∏ i, rename Sum.inr (A i (p i)) * monomial (e i) 1) * N.det := by
    exact Matrix.det_mul_column _ N
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have he : N i = N j := by funext k; simp [N, hij]
    have hz := Matrix.det_zero_of_row_eq hne he
    exact hp (by simp [ht, hz])
  have hn : N.det = rename Sum.inr M.det := by
    exact ((rename Sum.inr : MvPolynomial β K →ₐ[K] MvPolynomial (α ⊕ β) K).map_det M).symm
  rw [ht, hn, Finset.prod_mul_distrib, ← map_prod, prod_monomial_one,
    mul_comm (rename Sum.inr (∏ i, A i (p i))) (monomial _ 1), mul_assoc, ← map_mul] at hp
  let D := ∑ i, e i
  change coeff m (monomial D 1 * rename Sum.inr ((∏ i, A i (p i)) * M.det)) ≠ 0 at hp
  rw [coeff_monomial_mul'] at hp
  split_ifs at hp with hD
  · have hnz : coeff (m-D) (rename Sum.inr ((∏ i, A i (p i)) * M.det)) ≠ 0 :=
      fun hz => hp (by rw [hz, mul_zero])
    obtain ⟨u,hu,_⟩ := coeff_rename_ne_zero _ _ _ hnz
    refine ⟨⟨p,hinj⟩, fun j => ?_⟩
    have hz : (m-D) (Sum.inl j) = 0 := by
      rw [← hu]
      apply Finsupp.mapDomain_notin_range
      rintro ⟨b,hb⟩
      cases hb
    have hz' : m (Sum.inl j) = D (Sum.inl j) := by
      have hle : D (Sum.inl j) ≤ m (Sum.inl j) := hD _
      change m (Sum.inl j) - D (Sum.inl j) = 0 at hz
      omega
    rw [hz']
    simp [D, e, Finsupp.finset_sum_apply, Finsupp.mapDomain_apply Sum.inl_injective]
  · exact (hp rfl).elim

end IsingInAField
