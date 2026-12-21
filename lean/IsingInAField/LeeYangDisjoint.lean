import IsingInAField.LeeYangMerge
import IsingInAField.LeeYangBond

/-! The product of the independent bond factors before contracting any edge ends. -/

open scoped BigOperators

namespace IsingInAField

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

abbrev incidenceSource (e : E) : V ⊕ E × Bool := Sum.inr (e, false)
abbrev incidenceTarget (e : E) : V ⊕ E × Bool := Sum.inr (e, true)

/-- Original vertices and a pair of independent incidence vertices per edge. -/
def incidenceRegion (U : Finset V) (edges : Finset E) : Finset (V ⊕ E × Bool) :=
  U.image Sum.inl ∪ edges.biUnion fun e => {incidenceSource e, incidenceTarget e}

@[simp] theorem mem_incidenceRegion_inl (U : Finset V) (edges : Finset E) (v : V) :
    Sum.inl v ∈ incidenceRegion U edges ↔ v ∈ U := by
  simp [incidenceRegion]

@[simp] theorem mem_incidenceRegion_inr (U : Finset V) (edges : Finset E) (e : E) (b : Bool) :
    Sum.inr (e, b) ∈ incidenceRegion U edges ↔ e ∈ edges := by
  cases b <;> simp [incidenceRegion]

private abbrev incidenceCut (S : Finset (V ⊕ E × Bool)) (e : E) : Prop :=
  (incidenceSource e ∈ S ∧ incidenceTarget e ∉ S) ∨
    (incidenceSource e ∉ S ∧ incidenceTarget e ∈ S)

private theorem incidenceRegion_insert (U : Finset V) (edges : Finset E) (a : E) :
    incidenceRegion U (insert a edges) =
      insert (incidenceTarget a) (insert (incidenceSource a) (incidenceRegion U edges)) := by
  ext v
  rcases v with v | ⟨e, b⟩
  · simp
  · cases b <;> simp

private theorem indexedBoundaryWeight_incidence_insert {R : Type*} [CommMonoid R]
    (U : Finset V) (edges : Finset E) (q : E → R) {a : E} (ha : a ∉ edges)
    {S T : Finset (V ⊕ E × Bool)} (hS : S ⊆ incidenceRegion U edges)
    (hT : T ⊆ {incidenceSource a, incidenceTarget a}) :
    indexedBoundaryWeight (insert a edges) incidenceSource incidenceTarget q (T ∪ S) =
      (if incidenceCut T a then q a else 1) *
        indexedBoundaryWeight edges incidenceSource incidenceTarget q S := by
  let C := fun B : Finset (V ⊕ E × Bool) => fun e : E => incidenceCut B e
  have hfilter : edges.filter (C (T ∪ S)) = edges.filter (C S) := by
    ext e
    by_cases he : e ∈ edges
    · have hne : e ≠ a := fun h => ha (h ▸ he)
      have hl : incidenceSource e ∉ T := by
        intro h
        have hm := hT h
        simp [hne] at hm
      have hr : incidenceTarget e ∉ T := by
        intro h
        have hm := hT h
        simp [hne] at hm
      simp [C, incidenceCut, he, hl, hr]
    · simp [he]
  have hla : incidenceSource a ∉ S := fun h =>
    ha ((mem_incidenceRegion_inr U edges a false).mp (hS h))
  have hra : incidenceTarget a ∉ S := fun h =>
    ha ((mem_incidenceRegion_inr U edges a true).mp (hS h))
  have hcross : C (T ∪ S) a ↔ C T a := by simp [C, incidenceCut, hla, hra]
  have haF : a ∉ edges.filter (C S) := fun h => ha (Finset.mem_filter.mp h).1
  change (∏ e ∈ (insert a edges).filter (C (T ∪ S)), q e) =
    (if C T a then q a else 1) * ∏ e ∈ edges.filter (C S), q e
  rw [Finset.filter_insert, hfilter]
  by_cases h : C T a
  · rw [if_pos (hcross.mpr h), if_pos h, Finset.prod_insert haF]
  · rw [if_neg (fun h' => h (hcross.mp h')), if_neg h, one_mul]

private theorem indexedActivitySlice_incidence_insert {R : Type*} [CommSemiring R]
    (U : Finset V) (edges : Finset E) (q : E → R) {a : E} (ha : a ∉ edges)
    (T : Finset (V ⊕ E × Bool)) (hT : T ⊆ {incidenceSource a, incidenceTarget a})
    (x : (V ⊕ E × Bool) → R) :
    indexedActivitySlice (insert a edges) incidenceSource incidenceTarget q
      (incidenceRegion U edges) T x =
      (if incidenceCut T a then q a else 1) *
        indexedActivityPartition edges incidenceSource incidenceTarget q
          (incidenceRegion U edges) x := by
  unfold indexedActivitySlice indexedActivityPartition
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [indexedBoundaryWeight_incidence_insert U edges q ha (Finset.mem_powerset.mp hS) hT]
  ac_rfl

/-- Before contraction, the normalized configuration sum factors into one factor
per bond and one factor per original isolated vertex. -/
theorem indexedActivityPartition_incidence_product (U : Finset V) (edges : Finset E)
    (q : E → ℂ) (x : (V ⊕ E × Bool) → ℂ) :
    indexedActivityPartition edges incidenceSource incidenceTarget q
      (incidenceRegion U edges) x =
      (∏ v ∈ U, (1 + x (Sum.inl v))) *
        ∏ e ∈ edges, (1 + q e * (x (incidenceSource e) + x (incidenceTarget e)) +
          x (incidenceSource e) * x (incidenceTarget e)) := by
  induction edges using Finset.induction_on with
  | empty =>
    have hreg : incidenceRegion U (∅ : Finset E) =
        U.map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ E × Bool) := by
      simp [incidenceRegion, Finset.map_eq_image]
    rw [hreg, Finset.prod_empty, mul_one]
    simp only [indexedActivityPartition, indexedBoundaryWeight, indexedCutEdges,
      Finset.filter_empty, Finset.prod_empty, one_mul]
    rw [← Finset.prod_one_add, Finset.prod_map]
    rfl
  | @insert a edges ha ih =>
    have hL : incidenceSource a ∉ incidenceRegion U edges := fun h =>
      ha ((mem_incidenceRegion_inr U edges a false).mp h)
    have hR : incidenceTarget a ∉ insert (incidenceSource a) (incidenceRegion U edges) := by
      simpa using ha
    have h0 := indexedActivitySlice_incidence_insert U edges q ha ∅ (Finset.empty_subset _) x
    have hL' := indexedActivitySlice_incidence_insert U edges q ha {incidenceSource a}
      (by simp : {incidenceSource a} ⊆ {incidenceSource a, incidenceTarget a}) x
    have hR' := indexedActivitySlice_incidence_insert U edges q ha {incidenceTarget a}
      (by simp : {incidenceTarget a} ⊆ {incidenceSource a, incidenceTarget a}) x
    have hBoth := indexedActivitySlice_incidence_insert U edges q ha
      {incidenceSource a, incidenceTarget a} (Finset.Subset.rfl) x
    simp [incidenceCut] at h0 hL' hR' hBoth
    rw [incidenceRegion_insert, ← indexedActivitySlice_empty]
    simp only [indexedActivitySlice_insert hR, indexedActivitySlice_insert hL,
      insert_empty_eq, h0, hL', hR', hBoth]
    rw [Finset.prod_insert ha, ih]
    ring

/-- The independent factors have no zero when every activity is in the open disk. -/
theorem indexedDiskStable_incidence (U : Finset V) (edges : Finset E)
    (q : E → ℝ) (hq : ∀ e ∈ edges, 0 ≤ q e ∧ q e ≤ 1) :
    IndexedDiskStable edges incidenceSource incidenceTarget (fun e => (q e : ℂ))
      (incidenceRegion U edges) := by
  intro x hx
  rw [indexedActivityPartition_incidence_product]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro v hv hzero
    have hbound := hx (Sum.inl v) ((mem_incidenceRegion_inl U edges v).mpr hv)
    have hneg : x (Sum.inl v) = -1 := by linear_combination hzero
    simp [hneg] at hbound
  · apply Finset.prod_ne_zero_iff.mpr
    intro e he
    exact leeYang_bond_ne_zero (hq e he).1 (hq e he).2
      (hx _ ((mem_incidenceRegion_inr U edges e false).mpr he))
      (hx _ ((mem_incidenceRegion_inr U edges e true).mpr he))

end IsingInAField
