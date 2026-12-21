import IsingInAField.CornerScanTraversal
import IsingInAField.CornerCutPhysical

open scoped BigOperators

namespace IsingInAField

/-- The visited part of the physical finite corner at a cut. -/
noncomputable def finiteCornerVisited (N : ℕ) (a : ℕ → ℕ) : Finset (FiniteCornerVertex N) := by
  classical exact Finset.univ.filter fun v => cornerScanVisited a (finiteCornerVal v)

/-- Edges whose endpoints have both been visited. -/
noncomputable def finiteCornerVisitedEdges (N : ℕ) (a : ℕ → ℕ) :
    Finset (FiniteCornerVertex N × FiniteCornerVertex N) := by
  classical exact (CornerPhysical.edges N).filter fun e =>
    e.1 ∈ finiteCornerVisited N a ∧ e.2 ∈ finiteCornerVisited N a

private theorem finiteCornerVal_injective (N : ℕ) :
    Function.Injective (@finiteCornerVal N) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem finiteCornerLayer_lt {N : ℕ} (v : FiniteCornerVertex N) :
    cornerGridLayer (finiteCornerVal v) < N :=
  max_lt v.1.isLt v.2.isLt

/-- On an actual finite scan move, the new visited set inserts only the
incoming site's vertex, which was absent from the old visited set. -/
theorem CornerFiniteMove.visited_insert {N : ℕ} {a c : ℕ → ℕ}
    (h : CornerFiniteMove N a c) :
    ∃ (i : Fin N) (hc : IsCornerCut c),
      c i.val = a i.val+1 ∧ (∀ j < N, j ≠ i.val → c j = a j) ∧
      finiteCornerCutPoint hc i ∉ finiteCornerVisited N a ∧
      finiteCornerVisited N c = insert (finiteCornerCutPoint hc i) (finiteCornerVisited N a) := by
  classical
  obtain ⟨ha,hc,i,hi,hstep,hsame⟩ := h
  let j : Fin N := ⟨i,hi⟩
  let v := finiteCornerCutPoint hc j
  obtain ⟨hl,hb⟩ := cornerLayerVertex_coordinates i (c i) (hc.1 i)
  have hvl : cornerGridLayer (finiteCornerVal v) = i := by simpa [v,j] using hl
  have hvb : cornerGridIndex (finiteCornerVal v) = c i := by simpa [v,j] using hb
  have hnew : v ∉ finiteCornerVisited N a := by
    simp [finiteCornerVisited, cornerScanVisited, hvl, hvb, hstep]
  refine ⟨j,hc,hstep,hsame,hnew,?_⟩
  ext p
  simp only [finiteCornerVisited, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, cornerScanVisited]
  by_cases hp : cornerGridLayer (finiteCornerVal p) = i
  · rw [hp, hstep]
    constructor
    · intro hq
      by_cases hv : cornerGridIndex (finiteCornerVal p) ≤ a i
      · exact Or.inr hv
      · left
        apply finiteCornerVal_injective N
        have he : cornerGridIndex (finiteCornerVal p) = c i := by omega
        rw [finiteCornerVal_cutPoint]
        exact (cornerLayerVertex_layer_index (finiteCornerVal p)).symm.trans (congrArg₂ cornerLayerVertex hp he)
    · rintro (rfl | hp')
      · rw [hvb,hstep]
      · omega
  · rw [hsame _ (finiteCornerLayer_lt p) hp]
    exact ⟨Or.inr, fun h => h.resolve_left (fun e => hp (by simpa [e] using hvl))⟩

theorem CornerFiniteMove.visited_subset {N : ℕ} {a c : ℕ → ℕ}
    (h : CornerFiniteMove N a c) :
    finiteCornerVisited N a ⊆ finiteCornerVisited N c := by
  obtain ⟨i,hc,_,_,_,he⟩ := h.visited_insert
  rw [he]
  exact Finset.subset_insert _ _

theorem CornerFiniteMove.visitedEdges_subset {N : ℕ} {a c : ℕ → ℕ}
    (h : CornerFiniteMove N a c) :
    finiteCornerVisitedEdges N a ⊆ finiteCornerVisitedEdges N c := by
  classical
  intro e he
  obtain ⟨hm,h₁,h₂⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hm,h.visited_subset h₁,h.visited_subset h₂⟩

/-- A new physical edge at a scan step has the incoming site at one end
and an old frontier vertex at the other. -/
theorem CornerFiniteMove.charged_edge_on_frontier {N : ℕ} {a c : ℕ → ℕ}
    (h : CornerFiniteMove N a c) {e : FiniteCornerVertex N × FiniteCornerVertex N}
    (he : e ∈ SDiff.sdiff (finiteCornerVisitedEdges N c) (finiteCornerVisitedEdges N a)) :
    ∃ (i : Fin N) (hc : IsCornerCut c) (ha : IsCornerCut a),
      (e.1 = finiteCornerCutPoint hc i ∧ ∃ j, e.2 = finiteCornerCutPoint ha j) ∨
      (e.2 = finiteCornerCutPoint hc i ∧ ∃ j, e.1 = finiteCornerCutPoint ha j) := by
  classical
  obtain ⟨i,hc,hstep,_,hnew,hvis⟩ := h.visited_insert
  let v := finiteCornerCutPoint hc i
  have ha := h.1
  obtain ⟨hec,hea⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hE,h₁,h₂⟩ := Finset.mem_filter.mp hec
  have hstepE : CornerGridStep (finiteCornerVal e.1) (finiteCornerVal e.2) :=
    (Finset.mem_filter.mp hE).2
  have hneG {p q : CornerGridVertex} (h : CornerGridStep p q) : p ≠ q := by
    cases h with
    | right x y => intro hh; have h' := congrArg Prod.fst hh; simp at h'
    | up x y => intro hh; have h' := congrArg Prod.snd hh; simp at h'
  have hne : e.1 ≠ e.2 := fun heq => hneG hstepE (congrArg finiteCornerVal heq)
  rw [hvis] at h₁ h₂
  have hV : 0 < finiteCornerOffset a v := by
    obtain ⟨hl,hb⟩ := cornerLayerVertex_coordinates i.val (c i.val) (hc.1 i.val)
    change 0 < cornerCutOffset a (finiteCornerVal (finiteCornerCutPoint hc i))
    unfold cornerCutOffset
    rw [finiteCornerVal_cutPoint, hl,hb,hstep]
    omega
  have frontier (p : FiniteCornerVertex N) (hp : p ∈ finiteCornerVisited N a)
      (hadj : CornerGridAdj (finiteCornerVal p) (finiteCornerVal v)) :
      ∃ j, p = finiteCornerCutPoint ha j := by
    have hp' : cornerGridIndex (finiteCornerVal p) ≤ a (cornerGridLayer (finiteCornerVal p)) :=
      (Finset.mem_filter.mp hp).2
    have hz : finiteCornerOffset a p = 0 := by
      by_cases h0 : finiteCornerOffset a p = 0
      · exact h0
      · have hneg : finiteCornerOffset a p < 0 := by unfold finiteCornerOffset cornerCutOffset at *; omega
        exact ((not_lt_of_ge hV.le) ((cornerGridAdj_offset_sign ha hadj h0 hV.ne').mp hneg)).elim
    let j : Fin N := ⟨cornerGridLayer (finiteCornerVal p),finiteCornerLayer_lt p⟩
    have hidx : a j.val = cornerGridIndex (finiteCornerVal p) := by
      change a (cornerGridLayer (finiteCornerVal p)) = _
      unfold finiteCornerOffset cornerCutOffset at hz
      omega
    refine ⟨j,finiteCornerVal_injective N ?_⟩
    rw [finiteCornerVal_cutPoint, hidx]
    exact (cornerLayerVertex_layer_index (finiteCornerVal p)).symm
  refine ⟨i,hc,ha,?_⟩
  rcases Finset.mem_insert.mp h₁ with h₁ | h₁
  · have h₂' : e.2 ∈ finiteCornerVisited N a :=
      (Finset.mem_insert.mp h₂).resolve_left (fun hh => hne (h₁.trans hh.symm))
    exact Or.inl ⟨h₁,frontier e.2 h₂' (Or.inr (by simpa only [h₁] using hstepE))⟩
  · rcases Finset.mem_insert.mp h₂ with h₂ | h₂
    · exact Or.inr ⟨h₂,frontier e.1 h₁ (Or.inl (by simpa only [h₂] using hstepE))⟩
    · exact (hea (Finset.mem_filter.mpr ⟨hE,h₁,h₂⟩)).elim

end IsingInAField
