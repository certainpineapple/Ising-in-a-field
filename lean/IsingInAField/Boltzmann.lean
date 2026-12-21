import IsingInAField.Activity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Boltzmann weights and activities

A configuration is represented by its set of minus-spin vertices. This is a
bijection with spin functions V → {−1,1}: `spinAt` gives the corresponding
spin at each vertex.
-/

namespace IsingInAField

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The spin at a vertex in the configuration whose minus set is `minus`. -/
def spinAt (minus : Finset V) (v : V) : ℝ := if v ∈ minus then -1 else 1

/-- The finite-graph Ising partition function, summed over all minus sets. -/
noncomputable def boltzmannPartition (edges : Finset (V × V)) (K : V × V → ℝ)
    (h : V → ℝ) : ℝ :=
  ∑ minus ∈ (Finset.univ : Finset V).powerset,
    Real.exp ((∑ e ∈ edges, K e * spinAt minus e.1 * spinAt minus e.2) +
      ∑ v : V, h v * spinAt minus v)

/-- Factoring out the all-plus Boltzmann weight leaves the normalized
activity polynomial, for arbitrary real edge couplings and site fields. -/
theorem boltzmann_eq_exp_all_plus_mul_activity
    (edges : Finset (V × V)) (K : V × V → ℝ) (h : V → ℝ) :
    boltzmannPartition edges K h =
      Real.exp ((∑ e ∈ edges, K e) + ∑ v : V, h v) *
        activityPartition edges (fun e => Real.exp (-2 * K e))
          (fun v => Real.exp (-2 * h v)) := by
  classical
  unfold boltzmannPartition activityPartition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro minus hminus
  have hedge :
      (∑ e ∈ edges, K e * spinAt minus e.1 * spinAt minus e.2) =
        (∑ e ∈ edges, K e) +
          ∑ e ∈ cutEdges edges minus, -2 * K e := by
    classical
    rw [cutEdges, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro e he
    by_cases hi : e.1 ∈ minus <;> by_cases hj : e.2 ∈ minus <;>
      simp [spinAt, hi, hj] <;> ring
  have hsite :
      (∑ v : V, h v * spinAt minus v) =
        (∑ v : V, h v) + ∑ v ∈ minus, -2 * h v := by
    classical
    have hfilter : (Finset.univ : Finset V).filter (fun v => v ∈ minus) = minus := by
      ext v
      simp
    calc
      (∑ v : V, h v * spinAt minus v) =
          ∑ v : V, (h v + if v ∈ minus then -2 * h v else 0) := by
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hm : v ∈ minus
        · simp only [spinAt, if_pos hm]
          ring
        · simp [spinAt, hm]
      _ = (∑ v : V, h v) + ∑ v ∈ minus, -2 * h v := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
  rw [hedge, hsite]
  have hregroup :
      ((∑ e ∈ edges, K e) + (∑ e ∈ cutEdges edges minus, -2 * K e)) +
        ((∑ v : V, h v) + (∑ v ∈ minus, -2 * h v)) =
        ((∑ e ∈ edges, K e) + (∑ v : V, h v)) +
          ((∑ e ∈ cutEdges edges minus, -2 * K e) + (∑ v ∈ minus, -2 * h v)) := by
    ring
  rw [hregroup]
  simp only [Real.exp_add, Real.exp_sum, boundaryWeight]

end IsingInAField
