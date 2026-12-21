import IsingInAField.CriticalFoldingPhysicalGauge
import IsingInAField.CriticalFoldingRankedFrame

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- The physical amplitude matrix at site i of an L-site chain, with
left and right prefixes in original order. -/
noncomputable def criticalFoldingCutAt {L : ℕ} (φ : Bits L→ℂ)
    (i : ℕ) (hi : i≤L) : Matrix (Bits i) (Bits (L-i)) ℂ :=
  Matrix.of fun a b => φ (Fin.append a b ∘ Fin.cast (Nat.add_sub_of_le hi).symm)

/-- Exact positive-support Schmidt data at every cut. This chooses a
balanced pair independently at each cut; neighboring compatibility is
supplied separately by the original amplitude on adjacent slices. -/
structure CriticalFoldingCutData {L : ℕ} (φ : Bits L→ℂ) (i : ℕ) (hi : i≤L) where
  left : Matrix (Bits i) (Fin (criticalFoldingCutAt φ i hi).rank) ℂ
  right : Matrix (Fin (criticalFoldingCutAt φ i hi).rank) (Bits (L-i)) ℂ
  d : Fin (criticalFoldingCutAt φ i hi).rank→ℝ
  factor : criticalFoldingCutAt φ i hi=left*right
  pos : ∀ a, 0<d a
  leftGram : leftᴴ*left=diagonal (fun a => (d a : ℂ))
  rightGram : right*rightᴴ=diagonal (fun a => (d a : ℂ))

noncomputable def criticalFoldingCutData {L : ℕ} (φ : Bits L→ℂ) (i : ℕ) (hi : i≤L) :
    CriticalFoldingCutData φ i hi := by
  classical
  let M := criticalFoldingCutAt φ i hi
  let h := criticalFolding_ranked_balanced_frames M
  let U := Classical.choose h
  let V := Classical.choose (Classical.choose_spec h)
  let d := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  have ht := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  exact ⟨U,V,d,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2⟩

/-- A normalized physical state gives unit Frobenius mass to the
balanced Gram diagonal at every prefix cut. -/
theorem criticalFolding_cutData_mass {L : ℕ} (φ : Bits L→ℂ)
    (hφ : ∑ a, Complex.normSq (φ a)=1) (i : ℕ) (hi : i≤L) :
    let C := criticalFoldingCutData φ i hi
    (∑ a, ∑ b, Complex.normSq ((C.leftᴴ*C.left) a b))=1 ∧
    (∑ a, ∑ b, Complex.normSq ((C.right*C.rightᴴ) a b))=1 := by
  dsimp only
  let C := criticalFoldingCutData φ i hi
  have h := criticalFolding_balanced_mass (criticalFoldingCutAt φ i hi)
    C.left C.right C.d C.factor C.leftGram C.rightGram
  have hM : (∑ a, ∑ b, Complex.normSq (criticalFoldingCutAt φ i hi a b))=1 := by
    let e : Bits i×Bits (L-i) ≃ Bits L := (Fin.appendEquiv i (L-i)).trans
      (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hi)) (Equiv.refl Bool))
    rw [← Fintype.sum_prod_type']
    change (∑ a : Bits i×Bits (L-i), Complex.normSq (φ (e a))) = 1
    exact (e.sum_comp (fun a => Complex.normSq (φ a))).trans hφ
  refine ⟨h.symm.trans hM,?_⟩
  rw [C.rightGram,← C.leftGram]
  exact h.symm.trans hM

end CornerActualScan
end IsingInAField
