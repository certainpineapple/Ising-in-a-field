import IsingInAField.Coefficients
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic

/-! Reciprocity and the location of roots of the finite-volume activity polynomial. -/

namespace IsingInAField

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complementing the minus sets gives the reciprocal evaluation identity. -/
theorem activityPolynomial_eval_reciprocal (edges : Finset (V × V))
    (q : V × V → ℂ) (x : ℂ) (hx : x ≠ 0) :
    (activityPolynomial edges q).eval x =
      x ^ Fintype.card V * (activityPolynomial edges q).eval x⁻¹ := by
  classical
  simp only [activityPolynomial_eq_sum, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  apply Finset.sum_bij (fun S _ => Sᶜ)
  · intro S _
    exact Finset.mem_powerset.mpr (Finset.subset_univ Sᶜ)
  · intro S _ T _ hST
    simpa using hST
  · intro T _
    exact ⟨Tᶜ, Finset.mem_powerset.mpr (Finset.subset_univ Tᶜ), compl_compl T⟩
  · intro S _
    have hle := Finset.card_le_univ S
    have hpow : x ^ Fintype.card V * (x⁻¹) ^ (Fintype.card V - S.card) = x ^ S.card := by
      calc
        _ = (x ^ S.card * x ^ (Fintype.card V - S.card)) *
            (x⁻¹) ^ (Fintype.card V - S.card) := by
              rw [← pow_add, Nat.add_sub_of_le hle]
        _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
    rw [boundaryWeight_compl, Finset.card_compl,
      mul_left_comm (x ^ Fintype.card V), hpow]

/-- For the reciprocal polynomial, absence of interior zeros forces roots
onto the unit circle. -/
theorem activityPolynomial_root_norm_eq_one_of_noZero {edges : Finset (V × V)}
    {q : V × V → ℂ}
    (hno : ∀ z : ℂ, ‖z‖ < 1 → (activityPolynomial edges q).eval z ≠ 0)
    {x : ℂ} (hxroot : (activityPolynomial edges q).eval x = 0) : ‖x‖ = 1 := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact hno x hlt hxroot
  · have hxnorm : 0 < ‖x‖ := zero_lt_one.trans hgt
    have hx0 : x ≠ 0 := norm_pos_iff.mp hxnorm
    have hinv : ‖x⁻¹‖ < 1 := by
      rw [norm_inv]
      exact (inv_lt_one₀ hxnorm).2 hgt
    have hrec := activityPolynomial_eval_reciprocal edges q x hx0
    rw [hxroot] at hrec
    have hinvzero : (activityPolynomial edges q).eval x⁻¹ = 0 :=
      (mul_eq_zero.mp hrec.symm).resolve_left (pow_ne_zero _ hx0)
    exact hno x⁻¹ hinv hinvzero

end IsingInAField
