import IsingInAField.CornerScanFactors
import IsingInAField.CornerScanMonomials

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {a c : ℕ → ℕ}

theorem old_cutPoint_visited (ha : IsCornerCut a) (j : Fin N) :
    finiteCornerCutPoint ha j ∈ finiteCornerVisited N a := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [finiteCornerVal_cutPoint]
  obtain ⟨hl,hi⟩ := cornerLayerVertex_coordinates j.val (a j.val) (ha.1 _)
  unfold cornerScanVisited
  rw [hl,hi]

private theorem cornerMove_sides_distinct (x y : V N)
    (h : CornerGridStep (finiteCornerVal x) (finiteCornerVal y)) :
    ¬ CornerGridStep (finiteCornerVal y) (finiteCornerVal x) := by
  intro he
  have aux (v w : CornerGridVertex) (hvw : CornerGridStep v w) : v.1+v.2 < w.1+w.2 := by
    cases hvw <;> simp
  have hxy := aux _ _ h
  have hyx := aux _ _ he
  omega

/-- A scan step charges exactly one same-layer bond. Every other newly
charged bond joins the incoming site to another layer's old frontier. -/
theorem physicalScan_activeBond (h : CornerFiniteMove N a c) :
    ∃ (i : Fin N) (e : V N × V N),
      c i.val = a i.val+1 ∧ (∀ j < N, j ≠ i.val → c j = a j) ∧
      e ∈ SDiff.sdiff (finiteCornerVisitedEdges N c) (finiteCornerVisitedEdges N a) ∧
      ((e.1 = finiteCornerCutPoint h.1 i ∧ e.2 = finiteCornerCutPoint h.2.1 i) ∨
       (e.2 = finiteCornerCutPoint h.1 i ∧ e.1 = finiteCornerCutPoint h.2.1 i)) ∧
      ∀ f ∈ SDiff.sdiff (finiteCornerVisitedEdges N c) (finiteCornerVisitedEdges N a),
        f ≠ e → ∃ j : Fin N, j ≠ i ∧
          ((f.1 = finiteCornerCutPoint h.1 j ∧ f.2 = finiteCornerCutPoint h.2.1 i) ∨
           (f.2 = finiteCornerCutPoint h.1 j ∧ f.1 = finiteCornerCutPoint h.2.1 i)) := by
  classical
  obtain ⟨i,hc,hi,hrest,hnew,hvis⟩ := h.visited_insert
  let x := finiteCornerCutPoint h.1 i
  let y := finiteCornerCutPoint hc i
  have hx : x ∈ finiteCornerVisited N a := old_cutPoint_visited h.1 i
  have hy : y ∈ finiteCornerVisited N c := by
    rw [hvis]
    exact Finset.mem_insert_self _ _
  have hadj : CornerGridAdj (finiteCornerVal x) (finiteCornerVal y) := by
    have hb := hc.1 i.val
    rw [hi] at hb
    change CornerGridAdj (finiteCornerVal (finiteCornerCutPoint h.1 i))
      (finiteCornerVal (finiteCornerCutPoint hc i))
    rw [finiteCornerVal_cutPoint,finiteCornerVal_cutPoint,hi]
    exact cornerLayerVertex_succ_adj _ _ hb
  let e := if CornerGridStep (finiteCornerVal x) (finiteCornerVal y) then (x,y) else (y,x)
  have heDir : CornerPhysical.IsEdge e := by
    rcases hadj with hxy | hyx
    · simp [e,hxy,CornerPhysical.IsEdge]
    · have hn := cornerMove_sides_distinct y x hyx
      simpa [e,hn,CornerPhysical.IsEdge] using hyx
  have hex : (e.1 = x ∧ e.2 = y) ∨ (e.2 = x ∧ e.1 = y) := by
    dsimp [e]
    split <;> simp
  have hmem (f : V N × V N) (hf : CornerPhysical.IsEdge f)
      (hends : (f.1 = x ∧ f.2 = y) ∨ (f.2 = x ∧ f.1 = y)) :
      f ∈ SDiff.sdiff (finiteCornerVisitedEdges N c) (finiteCornerVisitedEdges N a) := by
    have hm : f ∈ CornerPhysical.edges N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    apply Finset.mem_sdiff.mpr
    rcases hends with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
    · exact ⟨Finset.mem_filter.mpr ⟨hm,h₁ ▸ h.visited_subset hx,h₂ ▸ hy⟩,
        fun hf => hnew (by simpa only [h₂] using (Finset.mem_filter.mp hf).2.2)⟩
    · exact ⟨Finset.mem_filter.mpr ⟨hm,h₁ ▸ hy,h₂ ▸ h.visited_subset hx⟩,
        fun hf => hnew (by simpa only [h₁] using (Finset.mem_filter.mp hf).2.1)⟩
  refine ⟨i,e,hi,hrest,hmem e heDir hex,hex,?_⟩
  intro f hf hfne
  have hfDir : CornerPhysical.IsEdge f := (Finset.mem_filter.mp
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1).2
  have huniq (hends : (f.1 = x ∧ f.2 = y) ∨ (f.2 = x ∧ f.1 = y)) : f = e := by
    have he (f : V N × V N) (h₁ : f.1 = x) (h₂ : f.2 = y) : f = (x,y) := Prod.ext h₁ h₂
    have he' (f : V N × V N) (h₂ : f.2 = x) (h₁ : f.1 = y) : f = (y,x) := Prod.ext h₁ h₂
    rcases hends with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
    · have hf' := he f h₁ h₂
      have hD : CornerGridStep (finiteCornerVal x) (finiteCornerVal y) := by simpa only [CornerPhysical.IsEdge,hf'] using hfDir
      simp [e,hD,hf']
    · have hf' := he' f h₂ h₁
      have hD : CornerGridStep (finiteCornerVal y) (finiteCornerVal x) := by simpa only [CornerPhysical.IsEdge,hf'] using hfDir
      simp [e,cornerMove_sides_distinct y x hD,hf']
  obtain ⟨k,hc',ha',hf'⟩ := h.charged_edge_on_frontier hf
  rcases hf' with ⟨hNew, j,hOld⟩ | ⟨hNew,j,hOld⟩
  · have ho : f.2 ∈ finiteCornerVisited N a := hOld ▸ old_cutPoint_visited ha' j
    have hn : f.1 = y := by
      have hfc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2.1
      rw [hvis] at hfc
      exact (Finset.mem_insert.mp hfc).resolve_right
        (fun hfa => (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfDir⟩,hfa,ho⟩))
    have hj : j ≠ i := by
      rintro rfl
      exact hfne (huniq (Or.inr ⟨hOld,hn⟩))
    exact ⟨j,hj,Or.inr ⟨hOld,hn⟩⟩
  · have ho : f.1 ∈ finiteCornerVisited N a := hOld ▸ old_cutPoint_visited ha' j
    have hn : f.2 = y := by
      have hfc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2.2
      rw [hvis] at hfc
      exact (Finset.mem_insert.mp hfc).resolve_right
        (fun hfa => (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfDir⟩,ho,hfa⟩))
    have hj : j ≠ i := by
      rintro rfl
      exact hfne (huniq (Or.inl ⟨hOld,hn⟩))
    exact ⟨j,hj,Or.inl ⟨hOld,hn⟩⟩

end CornerActualScan
end IsingInAField
