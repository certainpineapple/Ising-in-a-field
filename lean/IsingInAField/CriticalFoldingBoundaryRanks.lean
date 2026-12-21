import IsingInAField.CriticalFoldingCutFamily

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

theorem criticalFolding_rank_pos_at_cut {L : ℕ} (φ : Bits L→ℂ)
    (hφ : ∑ a, Complex.normSq (φ a)=1) (i : ℕ) (hi : i≤L) :
    0 < (criticalFoldingCutAt φ i hi).rank := by
  apply Nat.pos_of_ne_zero
  intro h0
  letI : IsEmpty (Fin (criticalFoldingCutAt φ i hi).rank) :=
    ⟨fun j => Fin.elim0 (Fin.cast h0 j)⟩
  have hh := (criticalFolding_cutData_mass φ hφ i hi).1
  rw [Finset.univ_eq_empty,Finset.sum_empty] at hh
  exact zero_ne_one hh

/-- The exterior bonds are one-dimensional for every normalized state. -/
theorem criticalFolding_boundary_ranks {L : ℕ} (φ : Bits L→ℂ)
    (hφ : ∑ a, Complex.normSq (φ a)=1) :
    (criticalFoldingCutAt φ 0 (by omega)).rank=1 ∧
    (criticalFoldingCutAt φ L le_rfl).rank=1 := by
  constructor
  · exact le_antisymm
      ((Matrix.rank_le_card_height (criticalFoldingCutAt φ 0 (by omega))).trans
        (by simp [Bits]))
      (criticalFolding_rank_pos_at_cut φ hφ 0 (by omega))
  · exact le_antisymm
      ((Matrix.rank_le_card_width (criticalFoldingCutAt φ L le_rfl)).trans
        (by simp [Bits]))
      (criticalFolding_rank_pos_at_cut φ hφ L le_rfl)

end CornerActualScan
end IsingInAField
