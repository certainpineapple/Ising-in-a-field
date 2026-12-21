import IsingInAField.CriticalFoldingOpenMPSBound
import IsingInAField.CriticalFoldingPrefixRecursion
import IsingInAField.CriticalFoldingBoundaryPhase

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Permuting physical row words, in particular reversing the right
end block, leaves the virtual Gram matrix exactly unchanged. -/
theorem criticalFolding_gram_row_reindex
    {P Q I : Type*} [Fintype P] [Fintype Q]
    (U : Matrix P I ℂ) (e : Q ≃ P) :
    (U.submatrix e id)ᴴ * (U.submatrix e id)=Uᴴ*U := by
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

/-- Reversing a suffix word in the doubled right-end construction is
only a reindexing, not a complex conjugation or a gauge change. -/
theorem criticalFolding_suffix_reflectedGram {D m k : ℕ} [NeZero D]
    (left : Fin (m+k) → Bool → Matrix (Fin D) (Fin D) ℂ)
    (right : Fin m → Bool → Matrix (Fin D) (Fin D) ℂ) :
    let A := Fin.append left right
    let V := criticalFoldingSuffixAmplitudes A m (by omega)
    let W : Matrix (Bits m) (Fin D) ℂ :=
      Matrix.of fun a j => scanMatrixProduct m (fun i => right i (a i.rev)) j 0
    Wᴴ*W = (V*Vᴴ)ᵀ := by
  dsimp only
  let e : Bits m ≃ Bits m := Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)
  let V := criticalFoldingSuffixAmplitudes (Fin.append left right) m (by omega)
  have hv : (Matrix.of fun (a : Bits m) (j : Fin D) =>
      scanMatrixProduct m (fun i => right i (a i.rev)) j 0) = Vᵀ.submatrix e id := by
    ext a j
    simp only [Matrix.of_apply,Matrix.submatrix_apply,Matrix.transpose_apply,
      criticalFoldingSuffixAmplitudes,V,id_eq]
    congr 1
    funext i
    have hi : (⟨m+k+m-m+i.val,by have := i.isLt; omega⟩ : Fin (m+k+m)) =
        Fin.natAdd (m+k) i := Fin.ext (by simp <;> omega)
    rw [hi,Fin.append_right]
    rfl
  rw [hv,criticalFolding_gram_row_reindex]
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

end CornerActualScan
end IsingInAField
