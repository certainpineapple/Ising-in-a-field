import IsingInAField.CornerHalfFactorInverse

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Chronological factors multiplied from last to first. -/
def reverseMatrixProduct {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] :
    (m : ℕ) → (Fin m → Matrix ι ι R) → Matrix ι ι R
  | 0, _ => 1
  | m+1, A => reverseMatrixProduct m (fun j => A j.succ) * A 0

theorem transpose_scanMatrixProduct {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (m : ℕ) (A : Fin m → Matrix ι ι R) :
    (scanMatrixProduct m A).transpose = reverseMatrixProduct m (fun j => (A j).transpose) := by
  induction m with
  | zero => simp [scanMatrixProduct,reverseMatrixProduct]
  | succ m ih =>
    rw [scanMatrixProduct,transpose_mul,ih,reverseMatrixProduct]

theorem halfCornerIncoming_transpose (N : ℕ) (q : ℝ) (j : Fin (N+1)) :
    (halfCornerIncoming N q j).transpose = halfCornerIncoming N q j := by
  ext a b
  simp only [halfCornerIncoming,Matrix.transpose_apply,Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro i _
  simp [cornerSpinBond,eq_comm]

/-- The first displayed identity of the half-corner factorization, with
the latest row indexed on the left. -/
theorem halfCornerTransfer_eq_reverseProduct (N : ℕ) (q x : ℝ) :
    halfCornerTransfer N q x =
      reverseMatrixProduct N (fun j =>
        diagonal (halfCornerRowValue N q x j.succ) * halfCornerIncoming N q j.succ) *
        diagonal (halfCornerRowValue N q x 0) *
        (cornerBasisMatrix (N+1) q (Real.sqrt (1-q^2))).transpose := by
  rw [halfCornerTransfer,halfCornerChronological,transpose_mul,transpose_scanMatrixProduct,diagonal_transpose]
  simp_rw [transpose_mul,diagonal_transpose,halfCornerIncoming_transpose]

private def halfBasisBit (q r : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a b => if a then (if b then r else 0) else if b then q else 1

theorem cornerBasisMatrix_isUnit (N : ℕ) (q r : ℝ) (hr : r ≠ 0) :
    IsUnit (cornerBasisMatrix N q r) := by
  let B : Matrix Bool Bool ℝ := halfBasisBit (-q/r) r⁻¹
  have hB : halfBasisBit q r * B = 1 := by
    ext a b
    cases a <;> cases b <;>
      simp [B,halfBasisBit,Matrix.mul_apply,Fintype.sum_bool,Matrix.one_apply,hr,
        div_eq_mul_inv, ← mul_assoc]
  have hA : cornerBasisMatrix N q r * cornerBitTensor (fun _ : Fin N => B) = 1 := by
    change cornerBitTensor (fun _ : Fin N => halfBasisBit q r) * cornerBitTensor (fun _ => B) = _
    rw [cornerBitTensor_mul]
    simp_rw [hB,cornerBitTensor_one]
  exact isUnit_iff_exists.mpr ⟨_,hA,Matrix.mul_eq_one_comm.mp hA⟩

theorem halfCornerTransfer_isUnit (N : ℕ) (q x : ℝ)
    (hq : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    IsUnit (halfCornerTransfer N q x) := by
  unfold halfCornerTransfer
  apply IsUnit.mul
  · rw [Matrix.isUnit_transpose]
    exact halfCornerChronological_isUnit N q x hq hq₁ hx
  · rw [Matrix.isUnit_transpose]
    apply cornerBasisMatrix_isUnit
    exact (Real.sqrt_pos.mpr (by nlinarith [mul_pos hq (sub_pos.mpr hq₁)] : 0 < 1-q^2)).ne'

end CornerActualScan
end IsingInAField
