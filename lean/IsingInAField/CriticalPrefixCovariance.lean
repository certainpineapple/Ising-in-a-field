import IsingInAField.CriticalPrefixPhaseDensity

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Two orthogonal completions of the same internal covariance block
give exactly the same reduced Gaussian density on the prefix. -/
theorem criticalPrefixPhase_density_depends_on_internal {m n : ℕ}
    (O O' : Matrix (Fin (m+n)) (Fin (m+n)) ℝ) (hO : O*O.transpose = 1)
    (hO' : O'*O'.transpose = 1)
    (hEq : ∀ i j : Fin m, O (Fin.castAdd n i) (Fin.castAdd n j) =
      O' (Fin.castAdd n i) (Fin.castAdd n j)) :
    criticalPrefixPartialTraceLinear m n (criticalJointProjector 1 O (by simp) hO (fun _ => false)) =
      criticalPrefixPartialTraceLinear m n (criticalJointProjector 1 O' (by simp) hO' (fun _ => false)) := by
  classical
  rw [criticalPrefixPhase_minor_expansion,criticalPrefixPhase_minor_expansion]
  apply congrArg (fun A : Matrix (Bits m) (Bits m) ℂ => ((2 : ℂ)⁻¹)^(m+n) • A)
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro J _
  let S : CriticalColumnSet (m+n) U.card := ⟨U,rfl⟩
  let w := criticalPhaseMinorWord S J
  change _ • (if ∀ i ∈ w, i.1.val < m then _ else (0 : Matrix (Bits m) (Bits m) ℂ)) =
    _ • (if ∀ i ∈ w, i.1.val < m then _ else (0 : Matrix (Bits m) (Bits m) ℂ))
  split_ifs with h
  · have hs (i : Fin U.card) : (criticalColumnOrder S i).val < m :=
      h (criticalColumnOrder S i,false) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    have hj (j : Fin U.card) : (criticalColumnOrder J j).val < m :=
      h (criticalColumnOrder J j,true) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    have he : O.submatrix (criticalColumnOrder S) (criticalColumnOrder J) =
        O'.submatrix (criticalColumnOrder S) (criticalColumnOrder J) := by
      ext i j
      exact hEq ⟨(criticalColumnOrder S i).val,hs i⟩ ⟨(criticalColumnOrder J j).val,hj j⟩
    rw [he]
  · simp

end CornerActualScan
end IsingInAField
