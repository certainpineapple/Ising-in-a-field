import IsingInAField.CornerScanTraversal
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace IsingInAField

/-- In a complete bottom-to-left scan, layer i is updated exactly
its width minus one times. This depends only on the one-site move law
and the actual two endpoint cuts. -/
theorem card_cornerScan_updates {N m : ℕ} (p : Fin (m+1) → ℕ → ℕ)
    (h₀ : p 0 = cornerBottomCut N) (h₁ : p (Fin.last m) = cornerLeftCut N)
    (j : Fin m → Fin N)
    (hj : ∀ t, p t.succ (j t).val = p t.castSucc (j t).val+1)
    (hfix : ∀ t i, i < N → i ≠ (j t).val → p t.succ i = p t.castSucc i)
    (i : Fin N) :
    (Finset.univ.filter (fun t => j t = i)).card = cornerLayerWidth i.val - 1 := by
  let w (t : Fin (m+1)) : ℤ := p t i.val
  have hz : cornerBottomCut N i.val = 0 := by
    change (if i.val < N then 0 else 0+(i.val-(N-1))) = _
    simp [i.isLt]
  have hzero : w 0 = 0 := by simp [w,h₀,hz]
  have hlast : w (Fin.last m) = 2 * (i.val : ℤ) := by
    simp [w,h₁,cornerLeftCut,cornerReflectScan,hz]
  have hstep (t : Fin m) : w t.succ - w t.castSucc = if j t = i then 1 else 0 := by
    by_cases ht : j t = i
    · have he := hj t
      rw [ht] at he
      simp [ht,w,he]
    · simp [ht,w,hfix t i.val i.isLt (fun he => ht (Fin.ext he.symm))]
  have htel : (∑ t : Fin m, (w t.succ - w t.castSucc)) = w (Fin.last m) - w 0 := by
    rw [Finset.sum_sub_distrib]
    have ha := Fin.sum_univ_succ w
    have hb := Fin.sum_univ_castSucc w
    omega
  simp_rw [hstep] at htel
  rw [hlast,hzero,sub_zero,← Finset.sum_filter] at htel
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at htel
  unfold cornerLayerWidth
  omega

end IsingInAField
