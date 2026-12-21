import IsingInAField.ActivitySlices
import IsingInAField.LeeYangContraction

/-! Contraction on the configuration sum of a finite indexed graph. -/

namespace IsingInAField

variable {E V : Type*} [DecidableEq V]

/-- Redirect the edges incident to one vertex to the other, retaining all edge IDs. -/
def mergeActivityVertex (keep drop v : V) : V := if v = drop then keep else v

/-- Nonvanishing for all site activities in the open unit disk on the finite region. -/
def IndexedDiskStable (edges : Finset E) (source target : E → V)
    (q : E → ℂ) (free : Finset V) : Prop :=
  ∀ x : V → ℂ, (∀ v ∈ free, ‖x v‖ < 1) →
    indexedActivityPartition edges source target q free x ≠ 0

private theorem indexedBoundaryWeight_merge_of_mem_iff {R : Type*} [CommMonoid R]
    (edges : Finset E) (source target : E → V) (q : E → R)
    (a b : V) {S T : Finset V}
    (hm : ∀ v, mergeActivityVertex a b v ∈ S ↔ v ∈ T) :
    indexedBoundaryWeight edges (mergeActivityVertex a b ∘ source)
      (mergeActivityVertex a b ∘ target) q S =
        indexedBoundaryWeight edges source target q T := by
  unfold indexedBoundaryWeight
  congr 1
  ext e
  simp only [indexedCutEdges, Finset.mem_filter, Function.comp_apply, hm]

/-- A contraction keeps the terms where the two original spins agree. -/
theorem indexedActivityPartition_after_merge {R : Type*} [CommSemiring R]
    (edges : Finset E) (source target : E → V) (q : E → R)
    (free : Finset V) {a b : V} (ha : a ∉ free) (hb : b ∉ free) (x : V → R) :
    indexedActivityPartition edges (mergeActivityVertex a b ∘ source)
      (mergeActivityVertex a b ∘ target) q (insert a free) x =
        indexedActivitySlice edges source target q free ∅ x +
          indexedActivitySlice edges source target q free {a, b} x * x a := by
  rw [← indexedActivitySlice_empty, indexedActivitySlice_insert ha, insert_empty_eq]
  have h0 :
      indexedActivitySlice edges (mergeActivityVertex a b ∘ source)
        (mergeActivityVertex a b ∘ target) q free ∅ x =
          indexedActivitySlice edges source target q free ∅ x := by
    unfold indexedActivitySlice
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun hv => ha ((Finset.mem_powerset.mp hS) hv)
    have hbS : b ∉ S := fun hv => hb ((Finset.mem_powerset.mp hS) hv)
    have hm : ∀ v, mergeActivityVertex a b v ∈ S ↔ v ∈ S := by
      intro v
      by_cases hv : v = b
      · subst v
        simp [mergeActivityVertex, haS, hbS]
      · simp [mergeActivityVertex, hv]
    simp only [Finset.empty_union, indexedBoundaryWeight_merge_of_mem_iff
      edges source target q a b hm]
  have h1 :
      indexedActivitySlice edges (mergeActivityVertex a b ∘ source)
        (mergeActivityVertex a b ∘ target) q free {a} x =
          indexedActivitySlice edges source target q free {a, b} x := by
    unfold indexedActivitySlice
    refine Finset.sum_congr rfl fun S _ => ?_
    have hm : ∀ v, mergeActivityVertex a b v ∈ ({a} ∪ S) ↔ v ∈ ({a, b} ∪ S) := by
      intro v
      by_cases hv : v = b
      · subst v
        simp [mergeActivityVertex]
      · simp [mergeActivityVertex, hv]
    rw [indexedBoundaryWeight_merge_of_mem_iff edges source target q a b hm]
  rw [h0, h1]

private theorem indexedActivityPartition_diagonal
    (edges : Finset E) (source target : E → V) (q : E → ℂ)
    (free : Finset V) {a b : V} (ha : a ∉ free) (hb : b ∉ free)
    (hab : a ≠ b) (x : V → ℂ) (t : ℂ) :
    indexedActivityPartition edges source target q (insert b (insert a free))
      (fun v => if v = a ∨ v = b then t else x v) =
        indexedActivitySlice edges source target q free ∅ x +
          (indexedActivitySlice edges source target q free {a} x +
            indexedActivitySlice edges source target q free {b} x) * t +
          indexedActivitySlice edges source target q free {a, b} x * t ^ 2 := by
  let y : V → ℂ := fun v => if v = a ∨ v = b then t else x v
  have hy : ∀ v ∈ free, y v = x v := by
    intro v hv
    have hva : v ≠ a := fun h => ha (h ▸ hv)
    have hvb : v ≠ b := fun h => hb (h ▸ hv)
    simp [y, hva, hvb]
  have hyA : y a = t := by simp [y]
  have hyB : y b = t := by simp [y]
  have hb' : b ∉ insert a free := by simp [Ne.symm hab, hb]
  have hSlice (S : Finset V) :
      indexedActivitySlice edges source target q free S y =
        indexedActivitySlice edges source target q free S x :=
    indexedActivitySlice_congr edges source target q free S hy
  change indexedActivityPartition edges source target q (insert b (insert a free)) y = _
  rw [← indexedActivitySlice_empty]
  simp only [indexedActivitySlice_insert hb', indexedActivitySlice_insert ha,
    hSlice, hyA, hyB, insert_empty_eq]
  ring

/-- Disk nonvanishing is preserved when two free vertices are contracted. -/
theorem indexedDiskStable_merge
    (edges : Finset E) (source target : E → V) (q : E → ℂ)
    (free : Finset V) {a b : V} (ha : a ∉ free) (hb : b ∉ free)
    (hab : a ≠ b)
    (hStable : IndexedDiskStable edges source target q (insert b (insert a free))) :
    IndexedDiskStable edges (mergeActivityVertex a b ∘ source)
      (mergeActivityVertex a b ∘ target) q (insert a free) := by
  intro x hx
  rw [indexedActivityPartition_after_merge edges source target q free ha hb]
  refine leeYang_contraction _
    (indexedActivitySlice edges source target q free {a} x +
      indexedActivitySlice edges source target q free {b} x) _ ?_
    (hx a (Finset.mem_insert_self a free))
  intro t ht
  rw [← indexedActivityPartition_diagonal edges source target q free ha hb hab x t]
  apply hStable
  intro v hv
  by_cases h : v = a ∨ v = b
  · rw [if_pos h]
    exact ht
  · rw [if_neg h]
    exact hx v ((Finset.mem_insert.mp hv).resolve_left (fun he => h (Or.inr he)))

end IsingInAField
