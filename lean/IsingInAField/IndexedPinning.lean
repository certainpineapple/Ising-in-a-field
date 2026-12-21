import IsingInAField.IndexedActivity

/-! Pinning plus spins by setting their site activities to zero. -/

open scoped BigOperators

namespace IsingInAField

variable {E V R : Type*} [DecidableEq V] [CommSemiring R]

/-- Setting the activities in a larger region outside W to zero restricts the
minus sets to W. The edges incident to the pinned vertices remain in the cut. -/
theorem indexedActivityPartition_pin_outside (edges : Finset E)
    (source target : E → V) (q : E → R) (U W : Finset V)
    (hWU : W ⊆ U) (x : V → R) :
    indexedActivityPartition edges source target q U
      (fun v => if v ∈ W then x v else 0) =
    indexedActivityPartition edges source target q W x := by
  classical
  let y : V → R := fun v => if v ∈ W then x v else 0
  change indexedActivityPartition edges source target q U y =
    indexedActivityPartition edges source target q W x
  symm
  calc
    indexedActivityPartition edges source target q W x =
        indexedActivityPartition edges source target q W y := by
      unfold indexedActivityPartition
      refine Finset.sum_congr rfl fun S hS => ?_
      congr 1
      exact Finset.prod_congr rfl fun v hv => (if_pos ((Finset.mem_powerset.mp hS) hv)).symm
    _ = indexedActivityPartition edges source target q U y := by
      unfold indexedActivityPartition
      refine Finset.sum_subset (Finset.powerset_mono.mpr hWU) fun S _ hSW => ?_
      obtain ⟨v, hvS, hvW⟩ := Finset.not_subset.mp
        (fun h => hSW (Finset.mem_powerset.mpr h))
      have hz : (∏ t ∈ S, y t) = 0 := Finset.prod_eq_zero hvS (if_neg hvW)
      rw [hz, mul_zero]

end IsingInAField
