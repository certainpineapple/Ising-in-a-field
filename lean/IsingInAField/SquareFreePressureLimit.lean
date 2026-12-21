import IsingInAField.SquareFreeBoundary
import IsingInAField.SquareRealPlusPressure

open Filter Topology

namespace IsingInAField

theorem tendsto_squareFreeRealPressure_of_pos (K H : ℝ) (hK : 0 ≤ K) (hH : 0 < H) :
    Tendsto (squareFreeRealPressure K H) atTop (𝓝 (squarePlusRealPressureLimit K H)) := by
  have h := (tendsto_squareFreeRealPressure_sub_plus K H hK).add
    (tendsto_squarePlusRealPressure K H hK hH)
  simpa only [squarePlusRealPressure, sub_add_cancel, zero_add] using h

theorem squareFreeRealPressure_neg_field (K H : ℝ) (L : ℕ) :
    squareFreeRealPressure K (-H) L = squareFreeRealPressure K H L := by
  simp only [squareFreeRealPressure, freeBoundaryPartition_neg_field]

theorem tendsto_squareFreeRealPressure_of_ne_zero (K H : ℝ) (hK : 0 ≤ K) (hH : H ≠ 0) :
    Tendsto (squareFreeRealPressure K H) atTop (𝓝 (squarePlusRealPressureLimit K |H|)) := by
  have h := tendsto_squareFreeRealPressure_of_pos K |H| hK (abs_pos.mpr hH)
  rcases le_or_gt 0 H with hn | hn
  · rwa [abs_of_nonneg hn] at h ⊢
  · simpa only [abs_of_neg hn, funext (squareFreeRealPressure_neg_field K H)] using h

/-- The field Lipschitz bound survives normalization by the box area. -/
theorem dist_squareFreeRealPressure_field_le (K H H' : ℝ) (L : ℕ) :
    dist (squareFreeRealPressure K H L) (squareFreeRealPressure K H' L) ≤ |H - H'| := by
  rcases L.eq_zero_or_pos with rfl | hL
  · simp [squareFreeRealPressure]
  · have h := abs_log_freeBoundaryPartition_sub_field (squareBox L) K H H'
    rw [squareBox_card_nat, Nat.cast_pow] at h
    have hp : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    rw [Real.dist_eq, squareFreeRealPressure, squareFreeRealPressure, ← sub_div, abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by rwa [mul_comm])

/-- Existence of the zero-field limit follows from the positive-field limits
and the uniform field Lipschitz bound. -/
theorem exists_tendsto_squareFreeRealPressure_zero (K : ℝ) (hK : 0 ≤ K) :
    ∃ p : ℝ, Tendsto (squareFreeRealPressure K 0) atTop (𝓝 p) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let h : ℝ := ε / 4
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp
    (tendsto_squareFreeRealPressure_of_pos K h hK hh).cauchySeq (ε / 4) (by positivity)
  refine ⟨N, fun L hL M hM => ?_⟩
  have h₁ := dist_squareFreeRealPressure_field_le K 0 h L
  have h₂ := dist_squareFreeRealPressure_field_le K h 0 M
  rw [zero_sub, abs_neg, abs_of_pos hh] at h₁
  rw [sub_zero, abs_of_pos hh] at h₂
  calc
    _ ≤ dist (squareFreeRealPressure K 0 L) (squareFreeRealPressure K h L) +
        (dist (squareFreeRealPressure K h L) (squareFreeRealPressure K h M) +
          dist (squareFreeRealPressure K h M) (squareFreeRealPressure K 0 M)) :=
      (dist_triangle _ (squareFreeRealPressure K h L) _).trans
        (add_le_add_left (dist_triangle _ (squareFreeRealPressure K h M) _) _)
    _ < ε := by linarith only [h₁, h₂, hN L hL M hM, hε, (show h = ε / 4 from rfl)]

/-- The actual free-boundary square pressure exists for every real field. -/
theorem exists_tendsto_squareFreeRealPressure (K H : ℝ) (hK : 0 ≤ K) :
    ∃ p : ℝ, Tendsto (squareFreeRealPressure K H) atTop (𝓝 p) := by
  by_cases hH : H = 0
  · subst H
    exact exists_tendsto_squareFreeRealPressure_zero K hK
  · exact ⟨_, tendsto_squareFreeRealPressure_of_ne_zero K H hK hH⟩

end IsingInAField
