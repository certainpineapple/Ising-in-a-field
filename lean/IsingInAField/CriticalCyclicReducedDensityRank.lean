import IsingInAField.CriticalCyclicCutSchmidtRank

open Matrix
open scoped ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- Express the arbitrary-origin rank statement directly in terms of
the two physical reduced density matrices. -/
theorem criticalStableCyclicCut_reducedDensity_rank_le {p q m : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (hs : criticalStableCut σ) (w : Bits (p+q) → ℂ)
    (rowLabel : Fin p → Fin m) (colLabel : Fin q → Fin m)
    (rowStart rowEnd colStart colEnd : Fin m → Fin (p+q))
    (hr : ∀ i, criticalCyclicArc (rowStart (rowLabel i)) (rowEnd (rowLabel i))
      (σ.symm (Fin.castAdd q i)))
    (hc : ∀ j, criticalCyclicArc (colStart (colLabel j)) (colEnd (colLabel j))
      (σ.symm (Fin.natAdd p j)))
    (hd : ∀ u v x, criticalCyclicArc (rowStart u) (rowEnd u) x →
      ¬ criticalCyclicArc (colStart v) (colEnd v) x) :
    (criticalReducedDensity σ w).rank ≤ 2^m *
      ((criticalSpinCutCoefficients σ w) * (criticalSpinCutCoefficients σ w)ᴴ).rank := by
  unfold criticalReducedDensity
  rw [Matrix.rank_self_mul_conjTranspose,Matrix.rank_self_mul_conjTranspose]
  exact criticalStableCyclicCut_schmidtRank_le σ hs w rowLabel colLabel
    rowStart rowEnd colStart colEnd hr hc hd

end CornerActualScan
end IsingInAField
