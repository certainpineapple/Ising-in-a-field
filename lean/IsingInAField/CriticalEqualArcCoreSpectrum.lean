import IsingInAField.CriticalPrefixCoreSpectrum
import IsingInAField.CriticalSingularBlockDiagonal
import IsingInAField.CriticalSingularScale
import Mathlib.Logic.Equiv.Fin.Rotate

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Coordinates at the two ends of all arcs, followed by their
central coordinates. -/
abbrev CriticalEqualArcCoreIndex (m n k : ℕ) :=
  ((Fin k × Fin m) ⊕ (Fin k × Fin m)) ⊕ (Fin (n-2*k) × Fin m)

def criticalEqualArcCoreOrder {m n k : ℕ} (h : 2*k ≤ n)
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    CriticalEqualArcCoreIndex m n k ≃ Fin m × Fin n :=
  (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) p))
    (Equiv.refl _)).trans
  ((Equiv.sumCongr (Equiv.sumProdDistrib (Fin k) (Fin k) (Fin m)).symm (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib (Fin k ⊕ Fin k) (Fin (n-2*k)) (Fin m)).symm.trans
      ((Equiv.prodCongr ((criticalEndpointOrder h).trans q) (Equiv.refl _)).trans
        (Equiv.prodComm _ _))))

def criticalEqualArcCoreSign {m : ℕ} (a : Fin m) : ℝ :=
  if a.val ≤ ((finRotate m).symm a).val then 1 else -1

/-- Two signed Hilbert corner blocks per even arc, placed at the two
interfaces with its neighboring odd arcs. -/
noncomputable def criticalEqualArcHilbertCore (m n k : ℕ) (h : 2*k ≤ n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  let R := criticalEqualArcCoreOrder h (Equiv.refl _) Fin.revPerm
  let C := criticalEqualArcCoreOrder h (finRotate m).symm (Equiv.refl _)
  let B₀ := Matrix.blockDiagonal (fun _ : Fin m => criticalHilbertCorner k)
  let B₁ := Matrix.blockDiagonal (fun a : Fin m => criticalEqualArcCoreSign a • criticalHilbertCorner k)
  Matrix.reindex R C (Matrix.fromBlocks (Matrix.fromBlocks B₀ 0 0 B₁) 0 0 0)

theorem criticalEqualArcHilbertCore_count (m n k : ℕ) (h : 2*k ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (criticalEqualArcHilbertCore m n k h) t).card =
      2*m*(Finset.univ.filter (fun i => t < criticalHilbertEigenvalue k i)).card := by
  unfold criticalEqualArcHilbertCore
  dsimp only
  rw [criticalSingularHigh_reindex _ _ _ ht,criticalSingularHigh_fromBlocks _ _ ht,
    criticalSingularHigh_fromBlocks _ _ ht,criticalSingularHigh_zero _ ht,add_zero,
    criticalSingularHigh_blockDiagonal _ ht,criticalSingularHigh_blockDiagonal _ ht]
  have he (a : Fin m) :
      (criticalSingularHigh (criticalEqualArcCoreSign a • criticalHilbertCorner k) t).card =
        (criticalSingularHigh (criticalHilbertCorner k) t).card := by
    unfold criticalEqualArcCoreSign
    split <;> rw [criticalSingularHigh_smul _ (by norm_num) ht] <;> simp
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,criticalHilbertCorner_singular_count k ht]
  simp only [Nat.cast_id]
  ring

end CornerActualScan
end IsingInAField
