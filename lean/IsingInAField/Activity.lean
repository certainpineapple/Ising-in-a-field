import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

/-!
# Finite-volume activity sum

This is the activity expansion in `paper/activity.tex` and
`paper/carpets/moments.tex`. Each undirected edge is supplied once as an
ordered pair of endpoints.
-/

open scoped BigOperators

namespace IsingInAField

variable {V R : Type*} [DecidableEq V]

/-- Edges that have exactly one endpoint in the set of minus spins. -/
def cutEdges (edges : Finset (V × V)) (minus : Finset V) : Finset (V × V) :=
  edges.filter fun e =>
    (e.1 ∈ minus ∧ e.2 ∉ minus) ∨ (e.1 ∉ minus ∧ e.2 ∈ minus)

/-- Product of the edge activities along the cut of the minus set. -/
def boundaryWeight [CommMonoid R] (edges : Finset (V × V))
    (q : V × V → R) (minus : Finset V) : R :=
  ∏ e ∈ cutEdges edges minus, q e

/-- Normalized finite-volume partition function in the site activities. -/
def activityPartition [Fintype V] [CommSemiring R] (edges : Finset (V × V))
    (q : V × V → R) (x : V → R) : R :=
  ∑ minus ∈ (Finset.univ : Finset V).powerset,
    boundaryWeight edges q minus * ∏ v ∈ minus, x v

end IsingInAField
