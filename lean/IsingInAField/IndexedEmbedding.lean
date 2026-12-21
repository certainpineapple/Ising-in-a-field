import IsingInAField.IndexedActivity

/-! Relabelling the vertices of a finite activity sum by an embedding. -/

open scoped BigOperators

namespace IsingInAField

private theorem powerset_map_embedding {V W : Type*}
    (i : V ↪ W) (U : Finset V) :
    (U.map i).powerset = U.powerset.map (Finset.mapEmbedding i).toEmbedding := by
  classical
  ext T
  simp only [Finset.mem_powerset, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply]
  constructor
  · intro hT
    refine ⟨U.filter fun v => i v ∈ T, Finset.filter_subset _ _, ?_⟩
    ext w
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩
      exact hv
    · intro hw
      obtain ⟨v, hvU, hv⟩ := Finset.mem_map.mp (hT hw)
      exact ⟨v, ⟨hvU, hv ▸ hw⟩, hv⟩
  · rintro ⟨S, hS, rfl⟩
    exact Finset.map_subset_map.mpr hS

/-- Embedding the vertex labels only reindexes the sum over minus configurations. -/
theorem indexedActivityPartition_map {E V W R : Type*}
    [DecidableEq V] [DecidableEq W] [CommSemiring R]
    (i : V ↪ W) (edges : Finset E) (source target : E → V)
    (q : E → R) (U : Finset V) (x : W → R) :
    indexedActivityPartition edges (i ∘ source) (i ∘ target) q (U.map i) x =
      indexedActivityPartition edges source target q U (x ∘ i) := by
  unfold indexedActivityPartition
  rw [powerset_map_embedding, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.prod_map]
  congr 1
  simp only [indexedBoundaryWeight, indexedCutEdges, Function.comp_apply, Finset.mem_map']

end IsingInAField
