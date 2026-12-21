import IsingInAField.CriticalParitySectorRank
import IsingInAField.CriticalReducedDensity

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Unsigned rearrangement of the spin amplitudes by the same site
ordering used for the fermionic cut. Its coefficient rank is the spin
Schmidt rank in the chosen product bases. -/
noncomputable def criticalSpinCutCoefficients {p q : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (w : Bits (p+q) → ℂ) : Matrix (Bits p) (Bits q) ℂ :=
  criticalCutCoefficients p q (fun a => w ((criticalReorderedBits σ).symm a))

/-- The signed occupation permutation contributes exactly its single
inversion sign to the reordered amplitude. -/
theorem criticalFermionicReorder_mulVec_eq {L : ℕ} (σ : Equiv.Perm (Fin L))
    (w : Bits L → ℂ) (a : Bits L) :
    (criticalFermionicReorder σ).mulVec w a =
      (-1 : ℂ)^criticalOccupiedInversions σ ((criticalReorderedBits σ).symm a) *
        w ((criticalReorderedBits σ).symm a) := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single ((criticalReorderedBits σ).symm a)]
  · simp [criticalFermionicReorder]
  · intro b _ hb
    have hn : a ≠ criticalReorderedBits σ b := fun h => hb
      ((criticalReorderedBits σ).injective (h.symm.trans
        ((criticalReorderedBits σ).apply_symm_apply a).symm))
    simp [criticalFermionicReorder, hn]
  · simp

/-- Apply the sector-rank theorem to the physical signed rearrangement
when the inversion sign is a function of row and column parities. -/
theorem criticalFermionicCut_rank_of_sectors {p q : ℕ} {u v : Type}
    [Fintype u] [Fintype v] (σ : Equiv.Perm (Fin (p+q)))
    (w : Bits (p+q) → ℂ) (r : Bits p → u) (c : Bits q → v) (z : u → v → ℂ)
    (h : ∀ a b,
      (-1 : ℂ)^criticalOccupiedInversions σ
        ((criticalReorderedBits σ).symm (Fin.append a b)) = z (r a) (c b)) :
    (criticalCutCoefficients p q ((criticalFermionicReorder σ).mulVec w)).rank ≤
      (Fintype.card u * Fintype.card v) * (criticalSpinCutCoefficients σ w).rank := by
  convert criticalRank_sector_multiplier (criticalSpinCutCoefficients σ w) r c z using 2
  ext a b
  simp only [criticalCutCoefficients,Matrix.of_apply,criticalFermionicReorder_mulVec_eq,h,
    criticalSpinCutCoefficients]

end CornerActualScan
end IsingInAField
