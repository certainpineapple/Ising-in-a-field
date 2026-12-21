import IsingInAField.Activity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

namespace IsingInAField

/-- Edge IDs retain parallel edges with the same pair of endpoints. -/
def indexedCutEdges {E V : Type*} [DecidableEq V] (edges : Finset E)
    (source target : E → V) (S : Finset V) : Finset E :=
  edges.filter fun e => (source e ∈ S ∧ target e ∉ S) ∨ (source e ∉ S ∧ target e ∈ S)

/-- Product of edge activities across an indexed multigraph cut. -/
def indexedBoundaryWeight {E V R : Type*} [DecidableEq V] [CommMonoid R]
    (edges : Finset E) (source target : E → V) (q : E → R) (S : Finset V) : R :=
  ∏ e ∈ indexedCutEdges edges source target S, q e

/-- Activity sum on a selected finite vertex region. -/
def indexedActivityPartition {E V R : Type*} [DecidableEq V] [CommSemiring R]
    (edges : Finset E) (source target : E → V) (q : E → R)
    (U : Finset V) (x : V → R) : R :=
  ∑ S ∈ U.powerset, indexedBoundaryWeight edges source target q S * ∏ v ∈ S, x v

/-- On ordered-pair edge IDs, indexed cut weights equal the ordinary cut weights. -/
theorem indexedBoundaryWeight_prod_eq_boundaryWeight {V R : Type*} [DecidableEq V]
    [CommMonoid R] (edges : Finset (V × V)) (q : V × V → R) (S : Finset V) :
    indexedBoundaryWeight edges Prod.fst Prod.snd q S = boundaryWeight edges q S := rfl

/-- The indexed partition sum over all vertices specializes to the standard partition. -/
theorem indexedActivityPartition_univ_eq_activityPartition {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] (edges : Finset (V × V))
    (q : V × V → R) (x : V → R) :
    indexedActivityPartition edges Prod.fst Prod.snd q Finset.univ x =
      activityPartition edges q x := rfl

/-- Restricting the finite region also restricts the pinned spin-set summation. -/
theorem indexedActivityPartition_eq_sum {E V R : Type*} [DecidableEq V]
    [CommSemiring R] (edges : Finset E) (source target : E → V) (q : E → R)
    (U : Finset V) (x : V → R) :
    indexedActivityPartition edges source target q U x =
      ∑ S ∈ U.powerset, indexedBoundaryWeight edges source target q S * ∏ v ∈ S, x v := rfl

end IsingInAField
