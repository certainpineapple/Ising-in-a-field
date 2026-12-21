import IsingInAField.CriticalPrefixCoreSpectrum
import IsingInAField.CriticalInterfaceEmbeddedResidual

open Matrix

namespace IsingInAField
namespace CornerActualScan

theorem criticalInterfaceCore_entry {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (i : Fin m) (j : Fin n) :
    criticalInterfaceCore hm hn i j =
      if i.val < k ∧ j.val < k then criticalInterfaceHilbert m n i j else 0 := by
  obtain ⟨i,rfl⟩ := (criticalIntervalSplit hm).surjective i
  obtain ⟨j,rfl⟩ := (criticalIntervalSplit hn).surjective j
  cases i <;> cases j <;>
    simp [criticalInterfaceCore,Matrix.reindex_apply,criticalIntervalSplit_left,
      criticalIntervalSplit_right,criticalInterfaceHilbert,criticalHilbertCorner,Fin.isLt]

theorem criticalEndpointOrder_left {n k : ℕ} (h : 2*k ≤ n) (i : Fin k) :
    (criticalEndpointOrder h (.inl (.inl i))).val = i.val := rfl

theorem criticalEndpointOrder_right {n k : ℕ} (h : 2*k ≤ n) (i : Fin k) :
    (criticalEndpointOrder h (.inl (.inr i))).val = n-(i.val+1) := rfl

theorem criticalEndpointOrder_center {n k : ℕ} (h : 2*k ≤ n) (i : Fin (n-2*k)) :
    (criticalEndpointOrder h (.inr i)).val = k+i.val := rfl

theorem criticalEndpointOrder_left_rev {n k : ℕ} (h : 2*k ≤ n) (i : Fin k) :
    ((criticalEndpointOrder h (.inl (.inl i))).rev).val = n-(i.val+1) := rfl

theorem criticalEndpointOrder_right_rev {n k : ℕ} (h : 2*k ≤ n) (i : Fin k) :
    ((criticalEndpointOrder h (.inl (.inr i))).rev).val = i.val := by
  rw [Fin.val_rev,criticalEndpointOrder_right]
  have := i.isLt
  omega

theorem criticalEndpointOrder_center_rev {n k : ℕ} (h : 2*k ≤ n) (i : Fin (n-2*k)) :
    ((criticalEndpointOrder h (.inr i)).rev).val = n-(k+i.val+1) := rfl

/-- The core sum at the two opposite prefix interfaces is exactly the
orthogonally reindexed direct sum used for its singular count. -/
theorem criticalPrefixHilbertCore_entry {m n k : ℕ} (hm : 2*k ≤ m) (hn : 2*k ≤ n)
    (i : Fin m) (j : Fin n) :
    criticalPrefixHilbertCore hm hn i j =
      criticalInterfaceCore (show k ≤ m by omega) (show k ≤ n by omega) i.rev j +
      criticalInterfaceCore (show k ≤ m by omega) (show k ≤ n by omega) i j.rev := by
  let R := (criticalEndpointOrder hm).trans Fin.revPerm
  let C := criticalEndpointOrder hn
  obtain ⟨i,rfl⟩ := R.surjective i
  obtain ⟨j,rfl⟩ := C.surjective j
  let B := (Matrix.fromBlocks (Matrix.fromBlocks (criticalHilbertCorner k) 0 0 (criticalHilbertCorner k))
      0 0 (0 : Matrix (Fin (m-2*k)) (Fin (n-2*k)) ℝ))
  have hb : criticalPrefixHilbertCore hm hn (R i) (C j) = B i j := by
    change (B.submatrix R.symm C.symm) (R i) (C j) = _
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [hb,criticalInterfaceCore_entry,criticalInterfaceCore_entry]
  have hR (x : (Fin k ⊕ Fin k) ⊕ Fin (m-2*k)) :
      R x = (criticalEndpointOrder hm x).rev := rfl
  rw [hR]
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp only [B,C,Fin.rev_rev,
      criticalEndpointOrder_left,criticalEndpointOrder_right,criticalEndpointOrder_center,
      criticalEndpointOrder_left_rev,criticalEndpointOrder_right_rev,criticalEndpointOrder_center_rev,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.zero_apply] <;>
    have hi := i.isLt <;> have hj := j.isLt <;>
    split_ifs
  all_goals try omega
  all_goals simp [criticalInterfaceHilbert,criticalHilbertCorner,criticalEndpointOrder_left,
    criticalEndpointOrder_right_rev,criticalEndpointOrder_right]
  left
  have hm' : m-(m-(i.val+1)+1)=i.val := by omega
  have hn' : n-(n-(j.val+1)+1)=j.val := by omega
  rw [hm',hn']

end CornerActualScan
end IsingInAField
