import IsingInAField.CriticalAlternatingColumn

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Split an even periodic row into pairs of consecutive sites without
crossing its designated seam. -/
def criticalTrialPairWord (k : ℕ) : Bits (2*k) ≃ (Fin k → Bool × Bool) where
  toFun a i := (a ⟨2*i.val,by have := i.isLt; omega⟩,
                a ⟨2*i.val+1,by have := i.isLt; omega⟩)
  invFun p i :=
    let j : Fin k := ⟨i.val/2,by have := i.isLt; omega⟩
    if i.val%2=0 then (p j).1 else (p j).2
  left_inv a := by
    funext i
    by_cases h : i.val%2=0
    · simp only [h,if_true]
      congr 1
      apply Fin.ext
      change 2*(i.val/2)=i.val
      omega
    · simp only [h,if_false]
      congr 1
      apply Fin.ext
      change 2*(i.val/2)+1=i.val
      omega
  right_inv p := by
    funext i
    apply Prod.ext
    · dsimp
      have hj : 2*i.val%2=0 := by omega
      simp only [hj,if_true]
      rw [show (⟨2*i.val/2,by have := i.isLt; omega⟩ : Fin k)=i from Fin.ext (by dsimp; omega)]
    · dsimp
      have hj : (2*i.val+1)%2≠0 := by omega
      simp only [hj,if_false]
      rw [show (⟨(2*i.val+1)/2,by have := i.isLt; omega⟩ : Fin k)=i from Fin.ext (by dsimp; omega)]

private theorem scanMatrixProduct_twoAtTime {D : ℕ} (k : ℕ)
    (M : Fin (2*k) → Matrix (Fin D) (Fin D) ℂ) :
    scanMatrixProduct (2*k) M =
      scanMatrixProduct k (fun i => M ⟨2*i.val,by have := i.isLt; omega⟩ *
        M ⟨2*i.val+1,by have := i.isLt; omega⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change scanMatrixProduct (2*k+1+1) M = _
    rw [scanMatrixProduct,scanMatrixProduct,scanMatrixProduct,ih,Matrix.mul_assoc]
    congr 1

/-- Grouping pairs in the original alternating trace gives the exact
block product, not a distinct transfer-vector convention. -/
theorem criticalAlternatingTrial_eq_pairProduct {D : ℕ}
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) (a : Bits (2*k)) :
    criticalAlternatingTrial A k a =
      Matrix.trace (scanMatrixProduct k (fun i =>
        A ((criticalTrialPairWord k a i).1) * (A ((criticalTrialPairWord k a i).2))ᴴ)) := by
  unfold criticalAlternatingTrial
  rw [scanMatrixProduct_twoAtTime]
  congr 1
  apply congrArg (scanMatrixProduct k)
  funext i
  have h₀ : 2*i.val%2=0 := by omega
  have h₁ : (2*i.val+1)%2≠0 := by omega
  simp only [h₀,h₁,if_true,if_false]
  rfl

end CornerActualScan
end IsingInAField
