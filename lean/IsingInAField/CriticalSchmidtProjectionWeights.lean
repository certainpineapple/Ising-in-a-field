import IsingInAField.CriticalSchmidtSupportBound
import IsingInAField.CriticalHermitianTrialMoments

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- Squared entries of a unitary matrix are doubly stochastic.
Summing over any row support gives the required spectral weights. -/
theorem criticalSchmidt_unitary_weights {X : Type*} [Fintype X] [DecidableEq X]
    (W : Matrix X X ℂ) (hW : W ∈ Matrix.unitaryGroup X ℂ) (s : Finset X) :
    let c (j : X) := ∑ i ∈ s, Complex.normSq (W i j)
    (∀ j, 0 ≤ c j) ∧ (∀ j, c j ≤ 1) ∧ (∑ j, c j) = (s.card : ℝ) := by
  classical
  have hL : W * Wᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using unitary.mul_star_self_of_mem hW
  have hR : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using unitary.star_mul_self_of_mem hW
  have hrow (i : X) : (∑ j, Complex.normSq (W i j)) = 1 := by
    have hh := congrArg (fun A : Matrix X X ℂ => (A i i).re) hL
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, mul_neg, sub_neg_eq_add, Matrix.one_apply_eq, Complex.one_re] using hh
  have hcol (j : X) : (∑ i, Complex.normSq (W i j)) = 1 := by
    have hh := congrArg (fun A : Matrix X X ℂ => (A j j).re) hR
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, neg_mul, sub_neg_eq_add, Matrix.one_apply_eq, Complex.one_re] using hh
  dsimp only
  refine ⟨fun j => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _, fun j => ?_, ?_⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => Complex.normSq_nonneg (W i j))).trans_eq (hcol j)
  · rw [Finset.sum_comm]
    simp [hrow]

/-- The projection of a Gram matrix to coordinate rows is the
eigenvalue-weighted diagonal of that projection in its eigenbasis. -/
theorem criticalSchmidt_projected_mass {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (U : Matrix X Y ℂ) (W : Matrix X X ℂ) (p : X → ℝ) (s : Finset X)
    (h : U * Uᴴ = W * Matrix.diagonal (fun j => (p j : ℂ)) * Wᴴ) :
    (∑ i ∈ s, ∑ y, Complex.normSq (U i y)) =
      ∑ j, (∑ i ∈ s, Complex.normSq (W i j)) * p j := by
  classical
  have hw (i : X) : (∑ y, Complex.normSq (U i y)) =
        ∑ j, Complex.normSq (W i j) * p j := by
    have hh := congrArg (fun A : Matrix X X ℂ => (A i i).re) h
    change ((U*Uᴴ) i i).re = ((W*diagonal (fun j => (p j : ℂ))*Wᴴ) i i).re at hh
    rw [Matrix.mul_apply,Matrix.mul_apply] at hh
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply, Complex.re_sum] at hh
    calc
      _ = ∑ y, (U i y * star (U i y)).re := by
        apply Finset.sum_congr rfl
        intro j _
        simp [Complex.normSq_apply, Complex.star_def, Complex.mul_re]
      _ = ∑ j, (W i j * (p j : ℂ) * star (W i j)).re := hh
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
        ring
  simp_rw [hw,Finset.sum_mul]
  exact Finset.sum_comm

end CornerActualScan
end IsingInAField
