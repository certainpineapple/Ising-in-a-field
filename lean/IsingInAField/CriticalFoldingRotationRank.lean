import IsingInAField.CriticalFoldingCutFamily
import IsingInAField.CriticalPhysicalTopIndex

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- A cut at an explicitly split length differs from the underlying
indexed cut only by a bijective reindexing of its suffix columns. -/
theorem criticalFolding_cut_rank_split (m n : ℕ) (w : Bits (m+n)→ℂ) :
    (criticalCutCoefficients m n w).rank =
      (criticalFoldingCutAt w m (by omega)).rank := by
  classical
  let e : Bits n ≃ Bits ((m+n)-m) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  have h : criticalCutCoefficients m n w =
      (criticalFoldingCutAt w m (by omega)).submatrix id e := by
    ext a b
    change w (Fin.append a b) = w (Fin.append a (b ∘ Fin.cast (by omega)) ∘ Fin.cast _)
    rw [Fin.append_cast_right] <;> congr 1
  rw [h]
  exact Matrix.rank_submatrix _ (Equiv.refl _) e

/-- The physical basis rotation splits exactly over contiguous words,
so it acts by left and transposed right multiplication at the cut. -/
theorem criticalFolding_rotate_cut (m n : ℕ) (w : Bits (m+n)→ℂ) :
    criticalCutCoefficients m n ((physicalRotationComplex (m+n)).mulVec w) =
      physicalRotationComplex m * criticalCutCoefficients m n w * (physicalRotationComplex n)ᵀ := by
  classical
  ext a b
  have he (x : Bits m) (y : Bits n) :
      physicalRotationComplex (m+n) (Fin.append a b) (Fin.append x y) =
        physicalRotationComplex m a x * physicalRotationComplex n b y := by
    simp only [physicalRotationComplex,RingHom.mapMatrix_apply,Matrix.map_apply,cornerBitTensor,
      Matrix.of_apply,Complex.ofReal_prod,Fin.prod_univ_add,Fin.append_left,Fin.append_right, map_mul]
  simp only [criticalCutCoefficients,Matrix.of_apply,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.mulVec, dotProduct]
  rw [← (Fin.appendEquiv m n).sum_comp (fun j =>
    physicalRotationComplex (m+n) (Fin.append a b) j*w j),Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change physicalRotationComplex (m+n) (Fin.append a b) (Fin.append y x) * w (Fin.append y x) = _
  rw [he]
  ring

/-- Unrotating the truncated state cannot violate any verified prefix
Schmidt-rank bound. The rotation acts on physical spins, not bonds. -/
theorem criticalFolding_rotation_rank_le {L : ℕ} (w : Bits L→ℂ) (i : ℕ) (hi : i≤L) :
    (criticalFoldingCutAt ((physicalRotationComplex L).mulVec w) i hi).rank ≤
      (criticalFoldingCutAt w i hi).rank := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [← criticalFolding_cut_rank_split i n,← criticalFolding_cut_rank_split i n,
    criticalFolding_rotate_cut]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end CornerActualScan
end IsingInAField
