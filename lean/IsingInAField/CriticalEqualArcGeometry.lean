import IsingInAField.CriticalPrefixHilbertSplit

namespace IsingInAField
namespace CornerActualScan

/-- Interleave even and odd numbered arcs while retaining the order
within each parity. -/
def criticalEqualArcParity (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (m+m) where
  toFun := Sum.elim (fun a => ⟨2*a.val,by omega⟩) (fun a => ⟨2*a.val+1,by omega⟩)
  invFun a := if a.val%2=0 then Sum.inl ⟨a.val/2,by omega⟩
    else Sum.inr ⟨a.val/2,by omega⟩
  left_inv a := by
    cases a with
    | inl i =>
      simp only [Sum.elim_inl]
      rw [if_pos (by omega)]
      congr 1
      apply Fin.ext
      change 2*i.val/2=i.val
      omega
    | inr i =>
      simp only [Sum.elim_inr]
      rw [if_neg (by omega)]
      congr 1
      apply Fin.ext
      change (2*i.val+1)/2=i.val
      omega
  right_inv a := by
    by_cases h : a.val%2 = 0
    · simp only [if_pos h,Sum.elim_inl]
      apply Fin.ext
      change 2*(a.val/2)=a.val
      omega
    · simp only [if_neg h,Sum.elim_inr]
      apply Fin.ext
      change 2*(a.val/2)+1=a.val
      omega

/-- Inverse of the fermionic reordering for 2m equal alternating arcs.
The first m arcs in the output order were the even original arcs. -/
def criticalEqualArcOldOrder (m n : ℕ) : Equiv.Perm (Fin (m*n+m*n)) :=
  (finSumFinEquiv : Fin (m*n) ⊕ Fin (m*n) ≃ Fin (m*n+m*n)).symm.trans
    ((Equiv.sumCongr (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm
      (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm).trans
      ((Equiv.sumProdDistrib (Fin m) (Fin m) (Fin n)).symm.trans
        ((Equiv.prodCongr (criticalEqualArcParity m) (Equiv.refl (Fin n))).trans
          ((finProdFinEquiv : Fin (m+m) × Fin n ≃ Fin ((m+m)*n)).trans
            (finCongr (Nat.add_mul m m n))))))

theorem criticalEqualArcOldOrder_even (m n : ℕ) (a : Fin m) (j : Fin n) :
    (criticalEqualArcOldOrder m n (Fin.castAdd (m*n) (finProdFinEquiv (a,j)))).val =
      (2*a.val)*n+j.val := by
  simp [criticalEqualArcOldOrder,criticalEqualArcParity,finProdFinEquiv_apply_val,
    finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_castAdd]
  ring

theorem criticalEqualArcOldOrder_odd (m n : ℕ) (a : Fin m) (j : Fin n) :
    (criticalEqualArcOldOrder m n (Fin.natAdd (m*n) (finProdFinEquiv (a,j)))).val =
      (2*a.val+1)*n+j.val := by
  rw [criticalEqualArcOldOrder,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
  simp [criticalEqualArcOldOrder,criticalEqualArcParity,finProdFinEquiv_apply_val,
    finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_castAdd]
  ring

/-- The actual physical phase operator on the reordered equal-arc cut. -/
noncomputable def criticalEqualArcCross (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (criticalReorderedPhaseCross (criticalEqualArcOldOrder m n).symm).submatrix
    (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n))
    (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n))

end CornerActualScan
end IsingInAField
