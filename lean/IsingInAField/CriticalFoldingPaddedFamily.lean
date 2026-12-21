import IsingInAField.CriticalFoldingCutFamily
import IsingInAField.CriticalFoldingPadComposition

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Use the embedding determined by the cut rank, not a distinct
per-site choice, to pad the same cut for both neighboring sites. -/
noncomputable def criticalFoldingPaddedLeft {L D : ℕ} (φ : Bits L→ℂ)
    (hr : ∀ i (hi : i≤L), (criticalFoldingCutAt φ i hi).rank≤D)
    (i : ℕ) (hi : i≤L) : Matrix (Bits i) (Fin D) ℂ :=
  criticalPadRect (Function.Embedding.refl _) (Fin.castLEEmb (hr i hi))
    (criticalFoldingCutData φ i hi).left

noncomputable def criticalFoldingPaddedRight {L D : ℕ} (φ : Bits L→ℂ)
    (hr : ∀ i (hi : i≤L), (criticalFoldingCutAt φ i hi).rank≤D)
    (n : ℕ) (hn : n≤L) : Matrix (Fin D) (Bits n) ℂ :=
  let i := L-n
  let hi : i≤L := Nat.sub_le _ _
  let e : Bits n ≃ Bits (L-i) :=
    Equiv.arrowCongr (finCongr (by dsimp [i]; omega)) (Equiv.refl Bool)
  criticalPadRect (Fin.castLEEmb (hr i hi)) (Function.Embedding.refl _)
    ((criticalFoldingCutData φ i hi).right.submatrix id e)

theorem criticalFolding_padded_left_mass {L D : ℕ} (φ : Bits L→ℂ)
    (hφ : ∑ a, Complex.normSq (φ a)=1)
    (hr : ∀ i (hi : i≤L), (criticalFoldingCutAt φ i hi).rank≤D)
    (i : ℕ) (hi : i≤L) :
    let U := criticalFoldingPaddedLeft φ hr i hi
    ∑ a, ∑ b, Complex.normSq ((Uᴴ*U) a b) = 1 := by
  dsimp only [criticalFoldingPaddedLeft]
  rw [criticalPadRect_conjTranspose,criticalPadRect_mul,criticalPadRect_frob_mass]
  exact (criticalFolding_cutData_mass φ hφ i hi).1

theorem criticalFolding_padded_right_mass {L D : ℕ} (φ : Bits L→ℂ)
    (hφ : ∑ a, Complex.normSq (φ a)=1)
    (hr : ∀ i (hi : i≤L), (criticalFoldingCutAt φ i hi).rank≤D)
    (n : ℕ) (hn : n≤L) :
    let V := criticalFoldingPaddedRight φ hr n hn
    ∑ a, ∑ b, Complex.normSq ((V*Vᴴ) a b) = 1 := by
  dsimp only [criticalFoldingPaddedRight]
  rw [criticalPadRect_conjTranspose,criticalPadRect_mul,criticalPadRect_frob_mass,
    Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  exact (criticalFolding_cutData_mass φ hφ _ _).2

end CornerActualScan
end IsingInAField
