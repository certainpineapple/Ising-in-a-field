import IsingInAField.CornerExteriorScan

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField

variable {τ W K : Type*} [Fintype τ] [DecidableEq τ] [DecidableEq W] [CommRing K]

/-- An indexed monomial scan coefficient is the sum of the scalar path
weights whose exponent sums and endpoints match the requested coefficient. -/
theorem coeff_scanMonomialPath_sum (m : ℕ)
    (D₀ : τ → K) (E₀ : τ → W →₀ ℕ)
    (D : Fin m → τ → τ → K) (E : Fin m → τ → τ → W →₀ ℕ)
    (a b : τ) (d : W →₀ ℕ) :
    coeff d (((diagonal (fun F => monomial (E₀ F) (D₀ F))) *
      scanMatrixProduct m (fun t => Matrix.of fun F G => monomial (E t F G) (D t F G))) a b) =
    ∑ p : Fin (m+1) → τ,
      if p 0 = a ∧ p (Fin.last m) = b ∧ d = E₀ a + ∑ t : Fin m, E t (p t.castSucc) (p t.succ)
      then D₀ a * ∏ t : Fin m, D t (p t.castSucc) (p t.succ) else 0 := by
  classical
  rw [scanMatrixProduct_initial_diagonal, coeff_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hprod (s : Finset (Fin m)) :
      (∏ t ∈ s, monomial (E t (p t.castSucc) (p t.succ)) (D t (p t.castSucc) (p t.succ))
        : MvPolynomial W K) =
        monomial (∑ t ∈ s, E t (p t.castSucc) (p t.succ)) (∏ t ∈ s, D t (p t.castSucc) (p t.succ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s ht ih =>
      rw [Finset.prod_insert ht, ih, monomial_mul, Finset.sum_insert ht, Finset.prod_insert ht]
  by_cases h₀ : p 0 = a <;> by_cases h₁ : p (Fin.last m) = b <;>
    simp [h₀,h₁,hprod,monomial_mul,coeff_monomial,eq_comm]

/-- If every scalar path product at a specified diagonal coefficient
vanishes except possibly the constant family, its coefficient is exactly
the product of the constant family's local factors. -/
theorem coeff_scanMonomialPath_eq_constant (m : ℕ)
    (D₀ : τ → K) (E₀ : τ → W →₀ ℕ)
    (D : Fin m → τ → τ → K) (E : Fin m → τ → τ → W →₀ ℕ)
    (a : τ) (d : W →₀ ℕ)
    (hd : d = E₀ a + ∑ t : Fin m, E t a a)
    (hunique : ∀ p : Fin (m+1) → τ,
      p 0 = a → p (Fin.last m) = a →
      d = E₀ a + ∑ t : Fin m, E t (p t.castSucc) (p t.succ) →
      D₀ a * (∏ t : Fin m, D t (p t.castSucc) (p t.succ)) ≠ 0 →
      ∀ t, p t = a) :
    coeff d (((diagonal (fun F => monomial (E₀ F) (D₀ F))) *
      scanMatrixProduct m (fun t => Matrix.of fun F G => monomial (E t F G) (D t F G))) a a) =
      D₀ a * ∏ t : Fin m, D t a a := by
  classical
  rw [coeff_scanMonomialPath_sum, Finset.sum_eq_single (fun _ => a)]
  · simp [hd]
  · intro p _ hp
    split_ifs with h
    · apply Classical.byContradiction
      intro hne
      exact hp (funext (hunique p h.1 h.2.1 h.2.2 hne))
    · rfl
  · simp

end IsingInAField
