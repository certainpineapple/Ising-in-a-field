import IsingInAField.CriticalEqualArcPhysicalRenyiLimit
import IsingInAField.CriticalCutOrderInvariance

open Filter Matrix
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

private theorem criticalPeriodicCut_renyi_canonical_nonempty :
    ∃ L₀ : ℕ, ∀ (p q : ℕ), 0 < p → L₀ ≤ p+q →
      ∀ (σ : Equiv.Perm (Fin (p+q))) (w : Bits (p+q) → ℂ),
        (∑ j, star (w j)*w j = 1) →
        (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (p+q))).mulVec w =
          (criticalPhysicalGridValue (p+q) true : ℂ) • w →
        ∀ α : ℝ, criticalPhysicalCutRenyi σ w α =
          ∑ j, criticalCrossRenyi α (criticalPhysicalCrossModes σ j) := by
  obtain ⟨L₀,h⟩ := criticalPeriodicCut_renyi_canonical
  refine ⟨L₀,?_⟩
  intro p q hp
  cases p with
  | zero => omega
  | succ p => exact h p q

/-- Actual top-state Rényi asymptotic for every translated alternating
cut, allowing any within-cut order (including the manuscript's stable
order) and shifts that depend on the size. The cut predicate compares
subsets in the original site coordinates. -/
theorem criticalEqualArcTranslated_renyi_limit {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    {m : ℕ} (hm : 0 < m)
    (σ : (n : ℕ) → Equiv.Perm (Fin (m*n+m*n)))
    (w : (n : ℕ) → Bits (m*n+m*n) → ℂ)
    (hw : ∀ᶠ n in atTop, (∑ j, star (w n j)*w n j = 1) ∧
      (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (m*n+m*n))).mulVec (w n) =
        (criticalPhysicalGridValue (m*n+m*n) true : ℂ) • w n)
    (hcut : ∀ᶠ n in atTop, ∃ k : Fin (m*n+m*n), ∀ x, criticalCutSitePredicate (σ n) x ↔
      criticalCutSitePredicate ((criticalCutCyclicShift k).symm.trans
        (criticalEqualArcOldOrder m n).symm) x) :
    Tendsto (fun n : ℕ => criticalPhysicalCutRenyi (σ n) (w n) α /
      Real.log ((m*n+m*n : ℕ) : ℝ))
      atTop (𝓝 ((m : ℝ)*((1+1/α)/12))) := by
  obtain ⟨L₀,hL₀⟩ := criticalPeriodicCut_renyi_canonical_nonempty
  apply (criticalEqualArcPhysical_renyi_limit hα hα₁ hm w hw).congr'
  filter_upwards [hw,hcut,eventually_ge_atTop (max 1 L₀)] with n hw' hcut' hn
  obtain ⟨k,hk⟩ := hcut'
  have hmn : n ≤ m*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ m by omega)
  have hn₁ : 1 ≤ n := (le_max_left _ _).trans hn
  have hL : L₀ ≤ m*n+m*n := by have := (le_max_right 1 L₀).trans hn; omega
  have hp : 0 < m*n := Nat.mul_pos hm (by omega)
  rw [hL₀ (m*n) (m*n) hp hL _ _ hw'.1 hw'.2,
    hL₀ (m*n) (m*n) hp hL _ _ hw'.1 hw'.2]
  rw [criticalCutCyclic_renyi_invariant hα _ _ k hk]

end CornerActualScan
end IsingInAField
