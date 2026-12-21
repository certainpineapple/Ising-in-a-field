import IsingInAField.CornerHalfHistory
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Tensor of one-bit matrices in the original bit-string basis. -/
def cornerBitTensor {N : ℕ} (M : Fin N → Matrix Bool Bool ℝ) : Matrix (Bits N) (Bits N) ℝ :=
  Matrix.of fun a b => ∏ i, M i (a i) (b i)

theorem cornerBitTensor_mul {N : ℕ} (A B : Fin N → Matrix Bool Bool ℝ) :
    cornerBitTensor A * cornerBitTensor B = cornerBitTensor (fun i => A i * B i) := by
  classical
  ext a b
  simp only [cornerBitTensor,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (s : Bool) => A i (a i) s * B i s (b i))).symm

theorem cornerBitTensor_one (N : ℕ) :
    cornerBitTensor (fun _ : Fin N => (1 : Matrix Bool Bool ℝ)) = 1 := by
  classical
  ext a b
  by_cases h : a = b
  · subst b
    simp [cornerBitTensor,Matrix.one_apply]
  · have h' : ∃ i, a i ≠ b i := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i,hi⟩ := h'
    simp only [cornerBitTensor,Matrix.of_apply,Matrix.one_apply,if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem cornerBitTensor_transpose {N : ℕ} (A : Fin N → Matrix Bool Bool ℝ) :
    (cornerBitTensor A).transpose = cornerBitTensor (fun i => (A i).transpose) := rfl

private def halfCornerBondBit (q : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of (cornerSpinBond q)

private noncomputable def halfCornerBondBitInverse (q : ℝ) : Matrix Bool Bool ℝ :=
  (1-q^2)⁻¹ • halfCornerBondBit (-q)

private theorem halfCornerBondBit_mul_inv (q : ℝ) (hq : q^2 < 1) :
    halfCornerBondBit q * halfCornerBondBitInverse q = 1 := by
  ext a b
  have h : 1-q^2 ≠ 0 := by linarith
  cases a <;> cases b <;>
    simp [halfCornerBondBit,halfCornerBondBitInverse,Matrix.mul_apply,Fintype.sum_bool,cornerSpinBond,
      Matrix.one_apply,smul_eq_mul] <;> field_simp <;> ring

/-- Explicit inverse of the incoming half transfer: the inactive bits
remain identities, and each active Ising bond is inverted separately. -/
noncomputable def halfCornerIncomingInverse (N : ℕ) (q : ℝ) (j : Fin (N+1)) :
    Matrix (Bits (N+1)) (Bits (N+1)) ℝ :=
  cornerBitTensor fun i => if i < j then 1 else halfCornerBondBitInverse q

theorem halfCornerIncoming_mul_inverse (N : ℕ) (q : ℝ) (hq : q^2 < 1) (j : Fin (N+1)) :
    halfCornerIncoming N q j * halfCornerIncomingInverse N q j = 1 := by
  have hA : halfCornerIncoming N q j =
      cornerBitTensor (fun i => if i < j then 1 else halfCornerBondBit q) := by
    ext a b
    unfold halfCornerIncoming cornerBitTensor
    simp only [Matrix.of_apply]
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> simp [Matrix.one_apply, halfCornerBondBit, *]
  rw [hA,halfCornerIncomingInverse,cornerBitTensor_mul,← cornerBitTensor_one (N+1)]
  apply congrArg cornerBitTensor
  funext i
  split_ifs <;> simp [halfCornerBondBit_mul_inv q hq]

theorem halfCornerRowValue_pos (N : ℕ) (q x : ℝ) (hq : 0 < q) (hx : 0 < x)
    (j : Fin (N+1)) (a : Bits (N+1)) :
    0 < halfCornerRowValue N q x j a := by
  unfold halfCornerRowValue
  have h (i : Fin N) : 0 < cornerSpinBond q (a i.castSucc) (a i.succ) := by
    unfold cornerSpinBond
    split_ifs <;> positivity
  exact mul_pos (by positivity) (Finset.prod_pos fun i _ => h i)

/-- All diagonal and incoming factors have explicit inverses throughout
the positive physical parameter range. -/
theorem halfCornerChronological_isUnit (N : ℕ) (q x : ℝ) (hq : 0 < q) (hq₁ : q < 1) (hx : 0 < x) :
    IsUnit (halfCornerChronological N q x) := by
  have hq₂ : q^2 < 1 := by nlinarith [mul_pos hq (sub_pos.mpr hq₁)]
  have hd (j : Fin (N+1)) : IsUnit (diagonal (halfCornerRowValue N q x j)) := by
    let D := diagonal (fun a => (halfCornerRowValue N q x j a)⁻¹)
    refine isUnit_iff_exists.mpr ⟨D,?_⟩
    suffices h : diagonal (halfCornerRowValue N q x j) * D = 1 from ⟨h,Matrix.mul_eq_one_comm.mp h⟩
    unfold D
    rw [diagonal_mul_diagonal,← diagonal_one]
    apply congrArg diagonal
    funext a
    exact mul_inv_cancel₀ (halfCornerRowValue_pos N q x hq hx j a).ne'
  have hg (j : Fin (N+1)) : IsUnit (halfCornerIncoming N q j) :=
    let h := halfCornerIncoming_mul_inverse N q hq₂ j
    isUnit_iff_exists.mpr ⟨_,h,Matrix.mul_eq_one_comm.mp h⟩
  have hscan {m : ℕ} (A : Fin m → Matrix (Bits (N+1)) (Bits (N+1)) ℝ)
      (hA : ∀ j, IsUnit (A j)) : IsUnit (scanMatrixProduct m A) := by
    induction m with
    | zero => exact isUnit_one
    | succ m ih =>
      rw [scanMatrixProduct]
      exact (hA 0).mul (ih _ (fun j => hA j.succ))
  exact (hd 0).mul (hscan _ (fun j => (hg j.succ).mul (hd j.succ)))

end CornerActualScan
end IsingInAField
