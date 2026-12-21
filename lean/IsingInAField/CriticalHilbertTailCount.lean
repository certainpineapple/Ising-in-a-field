import IsingInAField.CriticalHilbertOperatorTail
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_isometry_mulVec_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (U : Matrix ι κ ℝ) (hU : U.transpose*U = 1) (x : κ → ℝ) :
    (∑ i, (U.mulVec x i)^2) = ∑ j, (x j)^2 := by
  rw [show (∑ i, (U.mulVec x i)^2) = dotProduct (U.mulVec x) (U.mulVec x) by
      simp [dotProduct,pow_two]]
  rw [dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,hU,vecMul_one]
  simp [dotProduct,pow_two]

/-- No more eigenvalues can exceed the error threshold than the rank
of the dyadic Hilbert approximation. Eigenvalues here retain their
finite Hermitian multiplicities. -/
theorem criticalHilbertCorner_tail_count (n d : ℕ) :
    let H := criticalHilbertCorner n
    let hH := (criticalHilbertCorner_posSemidef n).isHermitian
    ((Finset.univ.filter (fun j : Fin n =>
      (4/Real.pi)*(1/2 : ℝ)^d < hH.eigenvalues j)).card : ℕ) ≤
      (Nat.log 2 n+1)*d := by
  classical
  dsimp only
  let H := criticalHilbertCorner n
  let hH := (criticalHilbertCorner_posSemidef n).isHermitian
  let K := (4/Real.pi)*(1/2 : ℝ)^d
  let B := criticalHilbertApproximation n d
  let S := Finset.univ.filter (fun i : Fin n => K < hH.eigenvalues i)
  let e (i : S) : Fin n := i.val
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let W := U.submatrix id e
  let g (i : S) := hH.eigenvalues i.val
  have hK : 0 ≤ K := by unfold K; positivity
  have hu : U.transpose*U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hW : W.transpose*W = 1 := by
    change (U.submatrix id e).transpose * U.submatrix id e = _
    rw [Matrix.transpose_submatrix,← Matrix.submatrix_mul _ _ e id e Function.bijective_id,hu]
    ext i j
    simp [Matrix.submatrix_apply,Matrix.one_apply,e,Subtype.val_inj]
  have hdiag : H*U = U*diagonal hH.eigenvalues := by
    have h := hH.star_mul_self_mul_eq_diagonal
    change star U * H * U = diagonal _ at h
    have hu' : U*star U = 1 := by
      rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.mul_eq_one_comm.mp hu
    have h' := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => U*A) h
    change U * ((star U * H) * U) = U * diagonal _ at h'
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc U (star U),hu',one_mul] at h'
    simpa only [RCLike.ofReal_real_eq_id,Function.id_comp] using h'
  have hHW : H*W = W*diagonal g := by
    ext i j
    have h := congrFun (congrFun hdiag i) j.val
    rw [Matrix.mul_diagonal,Matrix.mul_apply] at h ⊢
    exact h
  have hker (x : S → ℝ) (hx : (B*W).mulVec x = 0) : x = 0 := by
    by_cases hn : x = 0
    · exact hn
    exfalso
    have hxW : B.mulVec (W.mulVec x) = 0 := by rwa [Matrix.mulVec_mulVec]
    have hA := criticalHilbertApproximation_schur n d (W.mulVec x)
    change (∑ i, ((H-B).mulVec (W.mulVec x) i)^2) ≤ K^2*∑ i, (W.mulVec x i)^2 at hA
    rw [Matrix.sub_mulVec,hxW,sub_zero,Matrix.mulVec_mulVec,hHW,← Matrix.mulVec_mulVec,
      critical_isometry_mulVec_sq W hW,critical_isometry_mulVec_sq W hW] at hA
    simp only [Matrix.mulVec_diagonal] at hA
    have hlt : (∑ i : S, K^2*(x i)^2) < ∑ i : S, (g i*x i)^2 := by
      apply Finset.sum_lt_sum
      · intro i _
        have hi : K < g i := (Finset.mem_filter.mp i.property).2
        rw [mul_pow (g i)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK hi.le 2) (sq_nonneg _)
      · have hh : ∃ i, x i ≠ 0 := not_forall.mp (fun hz => hn (funext hz))
        obtain ⟨i,hi⟩ := hh
        have he : K < g i := (Finset.mem_filter.mp i.property).2
        refine ⟨i,Finset.mem_univ i,?_⟩
        rw [mul_pow (g i)]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ he hK (by decide : (2 : ℕ) ≠ 0)) (sq_pos_of_ne_zero hi)
    rw [← Finset.mul_sum] at hlt
    exact (not_le_of_gt hlt) hA
  have hinj : Function.Injective (B*W).mulVec := by
    intro x y he
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub,he,sub_self]
  have hcard : Fintype.card S = (B*W).rank := by
    have hlin : Function.Injective (B*W).mulVecLin := hinj
    rw [Matrix.rank,LinearMap.finrank_range_of_inj hlin,Module.finrank_pi]
  have hcount : S.card ≤ (Nat.log 2 n+1)*d := by
    rw [← Fintype.card_coe S,hcard]
    exact (Matrix.rank_mul_le_left B W).trans (criticalHilbertApproximation_rank n d)
  exact hcount

end CornerActualScan
end IsingInAField
