import IsingInAField.CriticalMPSArcProduct
import IsingInAField.CriticalEqualArcGeometry
import IsingInAField.CriticalFermionicCutRank

open Matrix

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalSiteProductTrial {L D : ℕ}
    (U : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ) (w : Bits L) : ℂ :=
  Matrix.trace (scanMatrixProduct L fun i => U i (w i))

/-- Spin Schmidt-rank bound for the actual canonical equal-arc cut.
The site matrices can be arbitrary, allowing the alternating pair and
its locally rotated tensors without additional hypotheses. -/
theorem criticalSiteProductTrial_equalArc_rank {m n D : ℕ} (hm : 0 < m)
    (U : Fin (m*n+m*n) → Bool → Matrix (Fin D) (Fin D) ℂ) :
    (criticalSpinCutCoefficients (criticalEqualArcOldOrder m n).symm
      (criticalSiteProductTrial U)).rank ≤ D^(m+m) := by
  classical
  let site (t : Fin (m+m)) (j : Fin n) : Fin (m*n+m*n) :=
    finCongr (Nat.add_mul m m n) (finProdFinEquiv (t,j))
  let even (t : Fin (m+m)) : Bool := decide (t.val % 2 = 0)
  let block (t : Fin (m+m)) (u : Bits (m*n)) :=
    scanMatrixProduct n (fun j => U (site t j)
      (u (finProdFinEquiv (⟨t.val/2, by have := t.isLt; omega⟩,j))))
  have hword (x y : Bits (m*n)) :
      criticalSpinCutCoefficients (criticalEqualArcOldOrder m n).symm
        (criticalSiteProductTrial U) x y =
      Matrix.trace (scanMatrixProduct (m+m) (fun t => if even t then block t x else block t y)) := by
    let a := ((criticalReorderedBits (criticalEqualArcOldOrder m n).symm).symm (Fin.append x y))
    change Matrix.trace (scanMatrixProduct (m*n+m*n) fun i => U i (a i)) = _
    have hgroup {T : ℕ} (h : (m+m)*n=T) (M : Fin T → Matrix (Fin D) (Fin D) ℂ) :
      scanMatrixProduct T M = scanMatrixProduct (m+m)
        (fun t => scanMatrixProduct n (fun j => M (finCongr h (finProdFinEquiv (t,j))))) := by
      subst T
      exact criticalMPS_scan_equal_arcs _ _ M
    rw [hgroup (Nat.add_mul m m n)]
    apply congrArg Matrix.trace
    apply congrArg (scanMatrixProduct (m+m))
    funext t
    have hhalf : t.val/2 < m := by have := t.isLt; omega
    let u : Fin m := ⟨t.val/2,hhalf⟩
    by_cases ht : t.val % 2 = 0
    · simp only [even,ht,decide_true,if_true,block]
      apply congrArg (scanMatrixProduct n)
      funext j
      have he : site t j = criticalEqualArcOldOrder m n
          (Fin.castAdd (m*n) (finProdFinEquiv (u,j))) := by
        apply Fin.ext
        rw [criticalEqualArcOldOrder_even]
        change j.val+n*t.val = (2*u.val)*n+j.val
        rw [show t.val=2*u.val by dsimp [u]; omega]; ring
      change U (site t j) (Fin.append x y ((criticalEqualArcOldOrder m n).symm (site t j))) = _
      simp only [he,Equiv.symm_apply_apply,Fin.append_left] <;> rfl
    · simp only [even,ht,decide_false,if_false,block]
      apply congrArg (scanMatrixProduct n)
      funext j
      have he : site t j = criticalEqualArcOldOrder m n
          (Fin.natAdd (m*n) (finProdFinEquiv (u,j))) := by
        apply Fin.ext
        rw [criticalEqualArcOldOrder_odd]
        change j.val+n*t.val = (2*u.val+1)*n+j.val
        rw [show t.val=2*u.val+1 by dsimp [u]; omega]; ring
      change U (site t j) (Fin.append x y ((criticalEqualArcOldOrder m n).symm (site t j))) = _
      simp only [he,Equiv.symm_apply_apply,Fin.append_right] <;> rfl
  rw [show criticalSpinCutCoefficients (criticalEqualArcOldOrder m n).symm
      (criticalSiteProductTrial U) = Matrix.of (fun x y => Matrix.trace
        (scanMatrixProduct (m+m) fun t => if even t then block t x else block t y))
    from Matrix.ext hword]
  have hRank (a : ℕ) (ha : 0<a) (s : Fin a → Bool)
      (U V : Fin a → Bits (m*n) → Matrix (Fin D) (Fin D) ℂ) :
    (Matrix.of fun x y => Matrix.trace (scanMatrixProduct a (fun t =>
      if s t then U t x else V t y))).rank ≤ D^a := by
    cases a with
    | zero => omega
    | succ a => simpa only [Fintype.card_fin] using criticalMPS_block_trace_rank a s U V
  exact hRank _ (by omega) even block block

end CornerActualScan
end IsingInAField
