import IsingInAField.CriticalSpectralMomentBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.OrderClosed

open Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- Raising a nonnegative log-convex sequence to the same nonnegative
real power preserves the three-term inequality. -/
theorem criticalLogConvex_rpow (m : ℕ → ℝ) (hm : ∀ j, 0 ≤ m j)
    (h : ∀ j, (m (j+1))^2 ≤ m j*m (j+2)) (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    ((m (j+1))^r)^2 ≤ (m j)^r*(m (j+2))^r := by
  have hh := Real.rpow_le_rpow (sq_nonneg (m (j+1))) (h j) hr
  rw [Real.mul_rpow (hm j) (hm (j+2))] at hh
  rw [← Real.rpow_natCast,← Real.rpow_mul (hm (j+1)),mul_comm r,
    Real.rpow_mul (hm (j+1)),Real.rpow_natCast]
  exact hh

/-- Passing fixed-j roots to their respective limits preserves the
log-convex inequalities, even when the pre-limit exponent varies. -/
theorem criticalLogConvex_root_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (m : ι → ℕ → ℝ) (r : ι → ℝ) (x : ℕ → ℝ)
    (hm : ∀ᶠ i in l, ∀ j, 0 ≤ m i j)
    (hr : ∀ᶠ i in l, 0 ≤ r i)
    (h : ∀ᶠ i in l, ∀ j, (m i (j+1))^2 ≤ m i j*m i (j+2))
    (hx : ∀ j, Tendsto (fun i => (m i j)^(r i)) l (𝓝 (x j))) :
    ∀ j, (x (j+1))^2 ≤ x j*x (j+2) := by
  intro j
  apply le_of_tendsto_of_tendsto ((hx (j+1)).pow 2) ((hx j).mul (hx (j+2)))
  filter_upwards [hm,hr,h] with i hm' hr' h'
  exact criticalLogConvex_rpow (m i) hm' h' (r i) hr' j

/-- The resulting growth bound used for the normalized column norms
once their trace-root limits and positivity have been identified. -/
theorem criticalLogConvex_root_limit_geometric {ι : Type*} {l : Filter ι} [l.NeBot]
    (m : ι → ℕ → ℝ) (r : ι → ℝ) (x : ℕ → ℝ)
    (hm : ∀ᶠ i in l, ∀ j, 0 ≤ m i j)
    (hr : ∀ᶠ i in l, 0 ≤ r i)
    (h : ∀ᶠ i in l, ∀ j, (m i (j+1))^2 ≤ m i j*m i (j+2))
    (hx : ∀ j, Tendsto (fun i => (m i j)^(r i)) l (𝓝 (x j)))
    (h₀ : x 0=1) (hpos : ∀ j, 0 < x j) : ∀ j, (x 1)^j≤x j :=
  criticalLogConvex_geometric_lower x h₀ hpos (criticalLogConvex_root_limit m r x hm hr h hx)

/-- Nonnegative log-convex sequences with x₀=1 obey the same geometric
lower bound even if x₁ vanishes. -/
theorem criticalLogConvex_geometric_lower_nonneg (x : ℕ → ℝ)
    (h₀ : x 0=1) (hn : ∀ j, 0 ≤ x j)
    (hc : ∀ j, (x (j+1))^2≤x j*x (j+2)) : ∀ j, (x 1)^j≤x j := by
  by_cases h : x 1 = 0
  · intro j
    cases j with
    | zero => simp [h₀]
    | succ j => simpa [h] using hn (j+1)
  · have hp (j : ℕ) : 0 < x j ∧ 0 < x (j+1) := by
      induction j with
      | zero => exact ⟨by rw [h₀]; exact zero_lt_one, lt_of_le_of_ne (hn 1) (Ne.symm h)⟩
      | succ j ih =>
        refine ⟨ih.2,?_⟩
        have hmul : 0<x j*x (j+2) := (pow_pos ih.2 2).trans_le (hc j)
        exact pos_of_mul_pos_right hmul ih.1.le
    exact criticalLogConvex_geometric_lower x h₀ (fun j => (hp j).1) hc

end CornerActualScan
end IsingInAField
