import IsingInAField.IndexedActivity
import IsingInAField.SquareActivity

/-! Restricting a square-lattice region while retaining its exterior plus bonds. -/

namespace IsingInAField

private theorem squareEdges_subset {U W : Finset LatticeVertex} (hWU : W ⊆ U) :
    squareEdges W ⊆ squareEdges U := by
  intro e he
  simp only [squareEdges, Finset.mem_union, Finset.mem_image] at he ⊢
  rcases he with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · refine Or.inl ⟨v, ?_, rfl⟩
    rcases hv with hv | ⟨w, hw, hleft⟩
    · exact Or.inl (hWU hv)
    · exact Or.inr ⟨w, hWU hw, hleft⟩
  · refine Or.inr ⟨v, ?_, rfl⟩
    rcases hv with hv | ⟨w, hw, hdown⟩
    · exact Or.inl (hWU hv)
    · exact Or.inr ⟨w, hWU hw, hdown⟩

/-- A cut of a minus set in the smaller region is already determined by its
incident lattice bonds, all of which are present for either region. -/
theorem squareEdges_cut_restrict {U W S : Finset LatticeVertex}
    (hWU : W ⊆ U) (hSW : S ⊆ W) :
    cutEdges (squareEdges U) S = cutEdges (squareEdges W) S := by
  ext e
  simp only [cutEdges, Finset.mem_filter]
  constructor
  · rintro ⟨he, hc⟩
    refine ⟨?_, hc⟩
    have hW : e.1 ∈ W ∨ e.2 ∈ W := hc.elim
      (fun h => Or.inl (hSW h.1)) (fun h => Or.inr (hSW h.2))
    simp only [squareEdges, Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨v, _, hr⟩ | ⟨v, _, hu⟩
    · rw [← hr] at hW ⊢
      rcases hW with hv | hv
      · exact squareEdges_outgoing_right W hv
      · have hleft : left (rightEdge v).2 = v := by
          apply Prod.ext
          · change v.1 + 1 - 1 = v.1
            omega
          · rfl
        simpa only [hleft] using squareEdges_incoming_left W hv
    · rw [← hu] at hW ⊢
      rcases hW with hv | hv
      · exact squareEdges_outgoing_up W hv
      · have hdown : down (upEdge v).2 = v := by
          apply Prod.ext
          · rfl
          · change v.2 + 1 - 1 = v.2
            omega
        simpa only [hdown] using squareEdges_incoming_down W hv
  · rintro ⟨he, hc⟩
    exact ⟨squareEdges_subset hWU he, hc⟩

/-- The indexed sum restricted to W is exactly the plus-boundary activity
polynomial of W, with the same cut weight for each permitted minus set. -/
theorem indexedActivityPartition_square_restrict {R : Type*} [CommSemiring R]
    {U W : Finset LatticeVertex} (hWU : W ⊆ U) (q : R) (x : LatticeVertex → R) :
    indexedActivityPartition (squareEdges U) Prod.fst Prod.snd (fun _ => q) W x =
      squareActivityPartition W q x := by
  unfold indexedActivityPartition squareActivityPartition
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [indexedBoundaryWeight_prod_eq_boundaryWeight]
  simp only [boundaryWeight, squareEdges_cut_restrict hWU (Finset.mem_powerset.mp hS)]

end IsingInAField
