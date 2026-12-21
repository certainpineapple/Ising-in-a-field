import IsingInAField.SquareActivity
import IsingInAField.Boltzmann
import Mathlib.Tactic.Ring

/-! Plus-boundary Boltzmann normalization on a finite square-lattice region. -/

namespace IsingInAField


/-- The plus-boundary finite-region partition function. Bonds incident to the
region, including bonds crossing its boundary, are included in `squareEdges`. -/
noncomputable def plusBoundaryPartition (region : Finset LatticeVertex)
    (K h : ℝ) : ℝ :=
  ∑ minus ∈ region.powerset,
    Real.exp ((∑ e ∈ squareEdges region, K * spinAt minus e.1 * spinAt minus e.2) +
      ∑ v ∈ region, h * spinAt minus v)

/-- The square-lattice Boltzmann sum factors into its all-plus weight and
the activity polynomial with edge activity `exp (-2 K)` and site activity
`exp (-2 h)`. -/
theorem plusBoundary_eq_activity
    (region : Finset LatticeVertex) (K h : ℝ) :
    plusBoundaryPartition region K h =
      Real.exp (K * (squareEdges region).card + h * region.card) *
        squareActivityPartition region (Real.exp (-2 * K))
          (fun _ => Real.exp (-2 * h)) := by
  classical
  unfold plusBoundaryPartition squareActivityPartition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro minus hminus
  have hsub : minus ⊆ region := Finset.mem_powerset.mp hminus
  have hedge :
      (∑ e ∈ squareEdges region,
          K * spinAt minus e.1 * spinAt minus e.2) =
        K * (squareEdges region).card +
          ∑ e ∈ cutEdges (squareEdges region) minus, -2 * K := by
    have hK : K * (squareEdges region).card = ∑ e ∈ squareEdges region, K := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hK, cutEdges, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro e he
    by_cases hi : e.1 ∈ minus <;> by_cases hj : e.2 ∈ minus <;>
      simp [spinAt, hi, hj] <;> ring
  have hsite :
      (∑ v ∈ region, h * spinAt minus v) =
        h * region.card + ∑ v ∈ minus, -2 * h := by
    have hfilter : region.filter (fun v => v ∈ minus) = minus := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun hv => hv.2, fun hv => ⟨hsub hv, hv⟩⟩
    calc
      (∑ v ∈ region, h * spinAt minus v) =
          ∑ v ∈ region, (h + if v ∈ minus then -2 * h else 0) := by
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hm : v ∈ minus <;> simp [spinAt, hm]
        ring
      _ = h * region.card + ∑ v ∈ minus, -2 * h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_filter, hfilter]
        ring
  rw [hedge, hsite]
  have hregroup :
      (K * (squareEdges region).card + ∑ e ∈ cutEdges (squareEdges region) minus, -2 * K) +
        (h * region.card + ∑ v ∈ minus, -2 * h) =
      (K * (squareEdges region).card + h * region.card) +
        ((∑ e ∈ cutEdges (squareEdges region) minus, -2 * K) + ∑ v ∈ minus, -2 * h) := by
    ring
  rw [hregroup]
  simp only [Real.exp_add, Real.exp_sum, boundaryWeight]


/-- Dividing by the all-plus Boltzmann weight gives the activity sum
in equation eq:poly of paper/activity.tex. -/
theorem plusBoundary_div_all_plus_eq_activity (region : Finset LatticeVertex) (K h : ℝ) :
    plusBoundaryPartition region K h /
        Real.exp (K * (squareEdges region).card + h * region.card) =
      squareActivityPartition region (Real.exp (-2 * K)) (fun _ => Real.exp (-2 * h)) := by
  apply (div_eq_iff (Real.exp_ne_zero _)).mpr
  simpa only [mul_comm] using plusBoundary_eq_activity region K h

end IsingInAField
