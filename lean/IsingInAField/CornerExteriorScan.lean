import IsingInAField.CornerCauchyBinet
import IsingInAField.CornerScanProduct
import Mathlib.Algebra.MvPolynomial.CommRing

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField

variable {n τ K : Type*}
variable [Fintype n] [DecidableEq n] [Fintype τ] [DecidableEq τ] [CommRing K]

omit [DecidableEq n] [Fintype τ] in
private theorem cornerFamily_embedding_mem (F : CornerExteriorFamily τ n) (i : n) :
    F.embedding i ∈ F.val := (F.enumeration i).property

/-- A diagonal matrix acts diagonally on finite subset families. -/
theorem cornerExteriorMatrix_diagonal (d : τ → K) :
    cornerExteriorMatrix (n := n) (diagonal d) =
      diagonal (fun F : CornerExteriorFamily τ n => ∏ i : n, d (F.embedding i)) := by
  classical
  apply Matrix.ext
  intro S T
  by_cases h : S = T
  · subst T
    have he : (diagonal d).submatrix S.embedding S.embedding =
        diagonal (fun i => d (S.embedding i)) := by
      ext i j
      simp [Matrix.diagonal_apply, S.embedding.injective.eq_iff]
    simp [cornerExteriorMatrix, he]
  · have hsub : ¬ T.val ⊆ S.val := by
      intro hs
      apply h
      apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le hs (by rw [S.property,T.property])).symm
    obtain ⟨v,hvT,hvS⟩ : ∃ v ∈ T.val, v ∉ S.val := by
      by_contra! hs
      exact hsub hs
    let j : n := T.enumeration.symm ⟨v,hvT⟩
    have hj : T.embedding j = v := by
      change (T.enumeration (T.enumeration.symm ⟨v,hvT⟩)).val = _
      simp
    have hz : ((diagonal d).submatrix S.embedding T.embedding).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      have hne : S.embedding i ≠ T.embedding j := by
        rw [hj]
        exact fun he => hvS (he ▸ cornerFamily_embedding_mem S i)
      simp [Matrix.diagonal_apply, hne]
    simp [cornerExteriorMatrix, Matrix.diagonal_apply, h, hz]

@[simp] theorem cornerExteriorMatrix_one :
    cornerExteriorMatrix (n := n) (1 : Matrix τ τ K) = 1 := by
  classical
  rw [← diagonal_one, cornerExteriorMatrix_diagonal]
  simp

/-- The exterior matrix commutes with the entire chronological scan
product, with no change of the chosen basis enumerations. -/
theorem cornerExteriorMatrix_scanMatrixProduct (m : ℕ) (M : Fin m → Matrix τ τ K) :
    cornerExteriorMatrix (n := n) (scanMatrixProduct m M) =
      scanMatrixProduct m (fun t => cornerExteriorMatrix (n := n) (M t)) := by
  induction m with
  | zero => simp [scanMatrixProduct]
  | succ m ih => rw [scanMatrixProduct, scanMatrixProduct, cornerExteriorMatrix_mul, ih]

/-- Monomial path expansion for an exterior scan. A nonzero coefficient
selects a path with the required endpoints, nonzero scalar factors, and
the exact sum of the path exponents. -/
theorem scanMonomialPath_of_coeff_ne_zero {W : Type*} (m : ℕ)
    (D₀ : τ → K) (E₀ : τ → W →₀ ℕ)
    (D : Fin m → τ → τ → K) (E : Fin m → τ → τ → W →₀ ℕ)
    (a b : τ) (d : W →₀ ℕ)
    (h : coeff d (((diagonal (fun F => monomial (E₀ F) (D₀ F))) *
      scanMatrixProduct m (fun t => Matrix.of fun F G => monomial (E t F G) (D t F G))) a b) ≠ 0) :
    ∃ p : Fin (m+1) → τ, p 0 = a ∧ p (Fin.last m) = b ∧ D₀ a ≠ 0 ∧
      (∀ t : Fin m, D t (p t.castSucc) (p t.succ) ≠ 0) ∧
      d = E₀ a + ∑ t : Fin m, E t (p t.castSucc) (p t.succ) := by
  classical
  rw [scanMatrixProduct_initial_diagonal, coeff_sum] at h
  obtain ⟨p,hp⟩ : ∃ p : Fin (m+1) → τ,
      coeff d ((if p 0 = a then monomial (E₀ a) (D₀ a) else 0) *
        (∏ t : Fin m, monomial (E t (p t.castSucc) (p t.succ)) (D t (p t.castSucc) (p t.succ))) *
          (if p (Fin.last m) = b then 1 else 0)) ≠ 0 := by
    by_contra! h'
    exact h (Finset.sum_eq_zero (fun p _ => h' p))
  have h₀ : p 0 = a := by by_contra he; exact hp (by simp [he])
  have h₁ : p (Fin.last m) = b := by by_contra he; exact hp (by simp [he])
  have hD₀ : D₀ a ≠ 0 := by intro he; exact hp (by simp [he])
  have hD (t : Fin m) : D t (p t.castSucc) (p t.succ) ≠ 0 := by
    intro he
    have hz : (∏ t : Fin m, monomial (E t (p t.castSucc) (p t.succ)) (D t (p t.castSucc) (p t.succ))
        : MvPolynomial W K) = 0 :=
      Finset.prod_eq_zero (f := fun t => monomial (E t (p t.castSucc) (p t.succ))
        (D t (p t.castSucc) (p t.succ))) (Finset.mem_univ t) (by simp [he])
    exact hp (by rw [hz]; simp)
  have hprod {s : Finset (Fin m)} :
      (∏ t ∈ s, monomial (E t (p t.castSucc) (p t.succ)) (D t (p t.castSucc) (p t.succ))
        : MvPolynomial W K) =
        monomial (∑ t ∈ s, E t (p t.castSucc) (p t.succ)) (∏ t ∈ s, D t (p t.castSucc) (p t.succ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s ht ih =>
      rw [Finset.prod_insert ht, ih, monomial_mul, Finset.sum_insert ht, Finset.prod_insert ht]
  refine ⟨p,h₀,h₁,hD₀,hD,?_⟩
  simp only [h₀,h₁,if_true,mul_one, hprod, monomial_mul, coeff_monomial] at hp
  by_contra he
  exact hp (by simp [he, Ne.symm he])

end IsingInAField
