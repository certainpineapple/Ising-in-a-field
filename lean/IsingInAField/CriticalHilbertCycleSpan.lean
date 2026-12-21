import IsingInAField.CriticalHilbertCumulative

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace IsingInAField
namespace CornerActualScan

/-- Positions relative to the first vertex, recorded in order around
a cycle with (m+1) vertices. -/
noncomputable def criticalHilbertCycleOffset {m : ℕ} (v : Fin m → ℝ) (i : Fin (m+1)) : ℝ :=
  ∑ j, if j.val < i.val then v j else 0

theorem criticalHilbertCycleOffset_continuous {m : ℕ} (i : Fin (m+1)) :
    Continuous (fun v : Fin m → ℝ => criticalHilbertCycleOffset v i) := by
  apply continuous_finset_sum
  intro j _
  by_cases h : j.val < i.val
  · simpa [h] using (continuous_apply j : Continuous (fun v : Fin m → ℝ => v j))
  · simpa [h] using (continuous_const : Continuous (fun _ : Fin m → ℝ => (0 : ℝ)))

theorem criticalHilbertCumulative_cons {m : ℕ} (t : ℝ) (v : Fin m → ℝ) (i : Fin (m+1)) :
    criticalHilbertCumulative (m+1) (Fin.cons t v) i = t+criticalHilbertCycleOffset v i := by
  rw [criticalHilbertCumulative_apply,Finset.sum_filter,Fin.sum_univ_succ]
  simp only [criticalHilbertCycleOffset,Fin.zero_le,if_true,Fin.cons_zero,Fin.cons_succ]
  congr 1

theorem criticalHilbertCycleOffset_zero {m : ℕ} (v : Fin m → ℝ) :
    criticalHilbertCycleOffset v 0 = 0 := by simp [criticalHilbertCycleOffset]

theorem criticalHilbertCycleOffset_last {m : ℕ} (v : Fin m → ℝ) :
    criticalHilbertCycleOffset v (Fin.last m) = ∑ j, v j := by
  simp [criticalHilbertCycleOffset,Fin.isLt]

theorem criticalHilbertCycleOffset_succ {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    criticalHilbertCycleOffset v i.succ - criticalHilbertCycleOffset v i.castSucc = v i := by
  rw [criticalHilbertCycleOffset,criticalHilbertCycleOffset,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hh : j.val < i.val+1 ↔ j.val < i.val := by
      have hne : j.val ≠ i.val := fun he => hj (Fin.ext he)
      omega
    simp [hh]
  · exact fun h => False.elim (h (Finset.mem_univ i))

/-- Width occupied by the lifted cycle, invariant under translation. -/
noncomputable def criticalHilbertCycleSpan {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (criticalHilbertCycleOffset v)) -
    (Finset.univ.inf' Finset.univ_nonempty (criticalHilbertCycleOffset v))

theorem criticalHilbertCycleSpan_nonneg {m : ℕ} (v : Fin m → ℝ) :
    0 ≤ criticalHilbertCycleSpan v :=
  sub_nonneg.mpr ((Finset.inf'_le _ (Finset.mem_univ 0)).trans
    (Finset.le_sup' _ (Finset.mem_univ 0)))

theorem criticalHilbertCycleSpan_continuous (m : ℕ) :
    Continuous (@criticalHilbertCycleSpan m) :=
  (Continuous.finset_sup'_apply _ fun i _ => criticalHilbertCycleOffset_continuous i).sub
    (Continuous.finset_inf'_apply _ fun i _ => criticalHilbertCycleOffset_continuous i)

theorem criticalHilbertCycleSpan_window {m : ℕ} (v : Fin m → ℝ) (T : ℝ) :
    (volume {t : ℝ | ∀ i : Fin (m+1),
      criticalHilbertCumulative (m+1) (Fin.cons t v) i ∈ Icc 0 T}).toReal =
      max 0 (T-criticalHilbertCycleSpan v) := by
  let a := criticalHilbertCycleOffset v
  let l := Finset.univ.inf' Finset.univ_nonempty a
  let h := Finset.univ.sup' Finset.univ_nonempty a
  obtain ⟨il,_,hil⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  obtain ⟨ih,_,hih⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  simp_rw [criticalHilbertCumulative_cons]
  exact criticalHilbertCycle_window a l h T (fun i => Finset.inf'_le a (Finset.mem_univ i))
    (fun i => Finset.le_sup' a (Finset.mem_univ i)) il ih hil.symm hih.symm

end CornerActualScan
end IsingInAField
