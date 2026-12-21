import IsingInAField.CriticalPeriodicPauli
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalModeOccupation (v : ℝ) (s : Bool) : ℝ :=
  (1 + chainSpin s * v)/2

noncomputable def criticalBinaryOccupationWeight {L : ℕ} (v : Fin L → ℝ) (s : Bits L) : ℝ :=
  ∏ j, criticalModeOccupation (v j) (s j)

noncomputable def criticalBinaryRenyi (α v : ℝ) : ℝ :=
  (1-α)⁻¹ * Real.log (∑ s : Bool, criticalModeOccupation v s ^ α)

theorem criticalModeOccupation_nonneg {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (s : Bool) :
    0 ≤ criticalModeOccupation v s := by
  cases s <;> simp [criticalModeOccupation,chainSpin] <;> linarith

private theorem criticalModeOccupation_sum_pos {v α : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 < ∑ s : Bool, criticalModeOccupation v s ^ α := by
  have hp : 0 < criticalModeOccupation v false := by
    simp [criticalModeOccupation,chainSpin]
    linarith
  rw [Fintype.sum_bool]
  exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (criticalModeOccupation_nonneg hv hv' true) _)
    (Real.rpow_pos_of_pos hp _)

/-- Rényi entropy of the exact product spectrum factorizes into
the sum of the single-mode entropies. -/
theorem criticalBinaryRenyi_factorization {L : ℕ} (v : Fin L → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hv' : ∀ j, v j ≤ 1) (α : ℝ) :
    (1-α)⁻¹ * Real.log (∑ s : Bits L, (criticalBinaryOccupationWeight v s) ^ α) =
      ∑ j, criticalBinaryRenyi α (v j) := by
  classical
  have hpow (s : Bits L) :
      (criticalBinaryOccupationWeight v s) ^ α =
        ∏ j, criticalModeOccupation (v j) (s j) ^ α := by
    unfold criticalBinaryOccupationWeight
    exact (Real.finset_prod_rpow Finset.univ (fun j => criticalModeOccupation (v j) (s j))
      (fun j _ => criticalModeOccupation_nonneg (hv j) (hv' j) _) α).symm
  simp_rw [hpow]
  rw [← Fintype.prod_sum (fun j s => criticalModeOccupation (v j) s ^ α)]
  rw [Real.log_prod Finset.univ _ (fun j _ => (criticalModeOccupation_sum_pos (α := α) (hv j) (hv' j)).ne'),Finset.mul_sum]
  rfl

end CornerActualScan
end IsingInAField
