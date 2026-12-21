import IsingInAField.IndexedActivity
import IsingInAField.PowersetSplit

/-! Coefficients of the indexed activity sum with selected spins fixed. -/

open scoped BigOperators

namespace IsingInAField

variable {E V R : Type*} [DecidableEq V] [CommSemiring R]

/-- The activity sum over free vertices with a fixed set of additional minus spins.
Only the free spins contribute site activities. -/
def indexedActivitySlice (edges : Finset E) (source target : E → V) (q : E → R)
    (free minus : Finset V) (x : V → R) : R :=
  ∑ S ∈ free.powerset, indexedBoundaryWeight edges source target q (minus ∪ S) *
    ∏ v ∈ S, x v

theorem indexedActivitySlice_empty (edges : Finset E) (source target : E → V)
    (q : E → R) (free : Finset V) (x : V → R) :
    indexedActivitySlice edges source target q free ∅ x =
      indexedActivityPartition edges source target q free x := by
  simp [indexedActivitySlice, indexedActivityPartition]

/-- A slice only uses site activities on the free vertices. -/
theorem indexedActivitySlice_congr (edges : Finset E) (source target : E → V)
    (q : E → R) (free minus : Finset V) {x y : V → R}
    (hxy : ∀ v ∈ free, x v = y v) :
    indexedActivitySlice edges source target q free minus x =
      indexedActivitySlice edges source target q free minus y := by
  unfold indexedActivitySlice
  refine Finset.sum_congr rfl fun S hS => ?_
  congr 1
  exact Finset.prod_congr rfl fun v hv => hxy v ((Finset.mem_powerset.mp hS) hv)

/-- Split a slice into the constant and linear terms in a new vertex activity. -/
theorem indexedActivitySlice_insert {a : V} {free : Finset V} (ha : a ∉ free)
    (edges : Finset E) (source target : E → V) (q : E → R)
    (minus : Finset V) (x : V → R) :
    indexedActivitySlice edges source target q (insert a free) minus x =
      indexedActivitySlice edges source target q free minus x +
        indexedActivitySlice edges source target q free (insert a minus) x * x a := by
  unfold indexedActivitySlice
  rw [sum_powerset_insert a free ha, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have haS : a ∉ S := fun hv => ha ((Finset.mem_powerset.mp hS) hv)
  rw [Finset.prod_insert haS, Finset.union_insert, Finset.insert_union]
  ac_rfl

end IsingInAField
