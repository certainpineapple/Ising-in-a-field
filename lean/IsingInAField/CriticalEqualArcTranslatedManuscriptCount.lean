import IsingInAField.CriticalEqualArcCanonicalRenyiLimit
import IsingInAField.CriticalEqualArcManuscriptCount
import IsingInAField.CriticalCutOrderInvariance

namespace IsingInAField
namespace CornerActualScan

/-- Exact physical threshold-count equality for arbitrary rotations
and stable or arbitrary within-cut reorderings of equal arcs. -/
theorem criticalEqualArcTranslated_count_eq (m n : ℕ)
    (σ : Equiv.Perm (Fin (m*n+m*n))) (k : Fin (m*n+m*n))
    (hcut : ∀ x, criticalCutSitePredicate σ x ↔
      criticalCutSitePredicate ((criticalCutCyclicShift k).symm.trans
        (criticalEqualArcOldOrder m n).symm) x) {t : ℝ} (ht : 0 ≤ t) :
    ((criticalSingularHigh (criticalReorderedPhaseCross σ) t).card : ℝ) =
      ((criticalSingularHigh (criticalEqualArcCross m n) t).card : ℝ) := by
  rw [criticalCutSameSubset_count _ _ hcut ht,criticalCutCyclic_count _ _ ht]
  rw [← criticalEqualArcPhysicalModes_count m n ht]
  unfold criticalModeCount criticalEqualArcPhysicalModes
  rw [criticalPhysicalCrossModes_count _ ht]

/-- Display (192) for all placements of the alternating arcs and any
order of the sites inside each side. The constants are uniform over them. -/
theorem criticalEqualArcTranslated_manuscript_count (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ N : ℕ, 0 < N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
        ∀ (σ : Equiv.Perm (Fin (m*n+m*n))) (k : Fin (m*n+m*n)),
          (∀ x, criticalCutSitePredicate σ x ↔
            criticalCutSitePredicate ((criticalCutCyclicShift k).symm.trans
              (criticalEqualArcOldOrder m n).symm) x) →
          ∀ {t : ℝ}, 0 < t → t < 1 →
            ((criticalSingularHigh (criticalReorderedPhaseCross σ) t).card : ℝ) ≤
              M*Real.log (2*(n : ℝ))*Real.log (M/t) + C*t^(-(1/(N : ℝ))) := by
  obtain ⟨M,hM,h⟩ := criticalEqualArcCross_manuscript_count m
  refine ⟨M,hM,?_⟩
  intro N hN
  obtain ⟨C,hC,hC'⟩ := h N hN
  refine ⟨C,hC,?_⟩
  intro n hn σ k hcut t ht ht₁
  rw [criticalEqualArcTranslated_count_eq m n σ k hcut ht.le]
  exact hC' hn ht ht₁

end CornerActualScan
end IsingInAField
