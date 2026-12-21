import IsingInAField.CriticalMomentumMultipliers
import Mathlib.LinearAlgebra.Matrix.Spectrum

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Internal and cross blocks of a row cut of the physical Majorana phase
matrix, using the inherited order within each side. -/
noncomputable def criticalPhaseInternal {L : ℕ} (I : Fin L → Prop) :
    Matrix {j // I j} {j // I j} ℝ :=
  (criticalPhaseMatrix L true).submatrix Subtype.val Subtype.val

noncomputable def criticalPhaseCross {L : ℕ} (I : Fin L → Prop) :
    Matrix {j // I j} {j // ¬ I j} ℝ :=
  (criticalPhaseMatrix L true).submatrix Subtype.val Subtype.val

private theorem orthogonal_row_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℝ) (hO : O * O.transpose = 1) (I : ι → Prop) [DecidablePred I] :
    (O.submatrix (Subtype.val : {j // I j} → ι) (Subtype.val : {j // I j} → ι)) *
        (O.submatrix (Subtype.val : {j // I j} → ι) (Subtype.val : {j // I j} → ι)).transpose +
      (O.submatrix (Subtype.val : {j // I j} → ι) (Subtype.val : {j // ¬ I j} → ι)) *
        (O.submatrix (Subtype.val : {j // I j} → ι) (Subtype.val : {j // ¬ I j} → ι)).transpose = 1 := by
  ext a b
  let f (k : ι) := O a.val k * O b.val k
  change (∑ k : {j // I j}, f k.val) + (∑ k : {j // ¬ I j}, f k.val) =
    (1 : Matrix {j // I j} {j // I j} ℝ) a b
  have h := Fintype.sum_subtype_add_sum_subtype I f
  rw [h]
  rw [← show (O * O.transpose) a.val b.val = ∑ k, f k by rfl, hO]
  simp only [Matrix.one_apply,Subtype.val_inj]

/-- The squares of singular values on the internal and cross sides add
to one at the matrix level. -/
theorem criticalPhaseInternal_add_cross {L : ℕ} (hL : 0 < L) (I : Fin L → Prop)
    [DecidablePred I] :
    criticalPhaseInternal I * (criticalPhaseInternal I).transpose +
      criticalPhaseCross I * (criticalPhaseCross I).transpose = 1 :=
  orthogonal_row_partition _ (Matrix.mul_eq_one_comm.mp (criticalPhaseMatrix_orthogonal L hL true)) I

/-- An internal squared singular value has the complementary cross
squared singular value on the same left singular vector. -/
theorem criticalPhaseCross_mulVec_of_internal {L : ℕ} (hL : 0 < L) (I : Fin L → Prop)
    [DecidablePred I] (v : {j // I j} → ℝ) (ν : ℝ)
    (hv : (criticalPhaseInternal I * (criticalPhaseInternal I).transpose).mulVec v = ν • v) :
    (criticalPhaseCross I * (criticalPhaseCross I).transpose).mulVec v = (1-ν) • v := by
  have h := congrArg (fun A : Matrix {j // I j} {j // I j} ℝ => A.mulVec v)
    (criticalPhaseInternal_add_cross hL I)
  simp only [Matrix.add_mulVec,Matrix.one_mulVec,hv] at h
  rw [sub_smul,one_smul]
  exact eq_sub_of_add_eq' h

end CornerActualScan
end IsingInAField
