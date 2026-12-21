import IsingInAField.CriticalSingularBlockCount
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix Polynomial

private theorem critical_eval_charpoly_nonzero {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix J J ℝ) {x : ℝ} (hx : x ≠ 0) :
    B.charpoly.eval x = x^(Fintype.card J)*(1-x⁻¹ • B).det := by
  rw [Matrix.charpoly,Matrix.eval_det,Matrix.matPolyEquiv_charmatrix,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,← Matrix.det_smul,smul_sub,smul_smul,mul_inv_cancel₀ hx,one_smul,
    Matrix.smul_one_eq_diagonal]
  rfl

namespace IsingInAField
namespace CornerActualScan

/-- Rectangular transposition preserves all strictly positive singular
threshold counts, even when the numbers of zero modes differ. -/
theorem criticalSingularHigh_transpose {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh A.transpose t).card = (criticalSingularHigh A t).card := by
  classical
  let G := criticalRightGram A
  let H := criticalRightGram A.transpose
  have hG : G = A.transpose*A := by simp [G,criticalRightGram,Matrix.conjTranspose_eq_transpose_of_trivial]
  have hH : H = A*A.transpose := by simp [H,criticalRightGram,Matrix.conjTranspose_eq_transpose_of_trivial]
  have hχ : G.charpoly * X^(Fintype.card ι+1) = H.charpoly * X^(Fintype.card κ+1) := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]
    by_cases hx : x = 0
    · simp [hx]
    · rw [critical_eval_charpoly_nonzero G hx,critical_eval_charpoly_nonzero H hx,hG,hH]
      have h := Matrix.det_one_sub_mul_comm (x⁻¹ • A.transpose) A
      rw [Matrix.smul_mul,Matrix.mul_smul] at h
      rw [h]
      simp only [pow_succ]
      ring
  rw [criticalSingularHigh_card_eq_gram_roots _ ht,criticalSingularHigh_card_eq_gram_roots _ ht]
  change (H.charpoly.roots.filter (fun x => t^2 < x)).card =
    (G.charpoly.roots.filter (fun x => t^2 < x)).card
  have hroots (p : ℝ[X]) (hp : p ≠ 0) (n : ℕ) :
      ((p*X^n).roots.filter (fun x => t^2 < x)) = p.roots.filter (fun x => t^2 < x) := by
    rw [Polynomial.roots_mul (mul_ne_zero hp (pow_ne_zero _ Polynomial.X_ne_zero)),
      Multiset.filter_add,Polynomial.roots_pow,Polynomial.roots_X]
    have hzero : (n • ({0} : Multiset ℝ)).filter (fun x => t^2 < x) = 0 := by
      rw [Multiset.filter_nsmul]
      simp [Multiset.filter_singleton,not_lt_of_ge (sq_nonneg t)]
    rw [hzero,add_zero]
  have hh := congrArg (fun p : ℝ[X] => p.roots.filter (fun x => t^2 < x)) hχ
  change ((G.charpoly*X^(Fintype.card ι+1)).roots.filter (fun x => t^2 < x)) =
    ((H.charpoly*X^(Fintype.card κ+1)).roots.filter (fun x => t^2 < x)) at hh
  rw [hroots _ (Matrix.charpoly_monic G).ne_zero,hroots _ (Matrix.charpoly_monic H).ne_zero] at hh
  exact congrArg Multiset.card hh.symm

end CornerActualScan
end IsingInAField
