import IsingInAField.CriticalPrefixManuscriptCount
import IsingInAField.CriticalPrefixComplement

namespace IsingInAField
namespace CornerActualScan

/-- The original prefix length need not be the shorter one.  The same
constants apply with the minimum of the two positive side lengths. -/
theorem criticalPrefixCross_manuscript_count_both_sides :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ N : ℕ, 0 < N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℕ}, 0 < p → 0 < q →
        ∀ {t : ℝ}, 0 < t → t < 1 →
          ((criticalSingularHigh
              (criticalReorderedPhaseCross (Equiv.refl (Fin (p+q)))) t).card : ℝ) ≤
            M*Real.log (2*((min p q : ℕ) : ℝ))*Real.log (M/t) +
              C*t^(-(1/(N : ℝ))) := by
  obtain ⟨M,hM,h⟩ := criticalPrefixCross_manuscript_count
  refine ⟨M,hM,?_⟩
  intro N hN
  obtain ⟨C,hC,hC'⟩ := h N hN
  refine ⟨C,hC,?_⟩
  intro p q hp hq t ht ht₁
  by_cases h : p ≤ q
  · rw [min_eq_left h]
    exact hC' hp h ht ht₁
  · have h' : q ≤ p := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [min_eq_right h', criticalPrefixCross_swap q p,
      criticalSingularHigh_reindex _ _ _ ht.le, criticalSingularHigh_transpose _ ht.le]
    exact hC' hq h' ht ht₁

end CornerActualScan
end IsingInAField
