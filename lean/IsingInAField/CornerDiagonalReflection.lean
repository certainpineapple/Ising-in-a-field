import IsingInAField.CornerLayerBondCounts

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ}

/-- Reflection in the diagonal of the actual finite corner. -/
def cornerSwap (N : ℕ) : V N ≃ V N := Equiv.prodComm _ _

/-- Vertices strictly on the lower side of the diagonal. The corresponding
upper vertices are their reflected partners. -/
abbrev LowerCorner (N : ℕ) := {v : V N // v.2 < v.1}

/-- The cut on the main diagonal identifies both half-corners with the
same finite vertex type. -/
def cornerDiagonalSplit (N : ℕ) : V N ≃ Fin N ⊕ (LowerCorner N ⊕ LowerCorner N) where
  toFun v := if hl : v.2 < v.1 then Sum.inr (Sum.inl ⟨v,hl⟩)
    else if hu : v.1 < v.2 then Sum.inr (Sum.inr ⟨cornerSwap N v,hu⟩)
    else Sum.inl v.1
  invFun := Sum.elim (fun i => (i,i))
    (Sum.elim Subtype.val (fun v => cornerSwap N v.val))
  left_inv v := by
    by_cases hl : v.2 < v.1
    · simp [hl]
    · by_cases hu : v.1 < v.2
      · simp [hl,hu,cornerSwap]
      · have he : v.1 = v.2 := le_antisymm (le_of_not_gt hl) (le_of_not_gt hu)
        simp only [dif_neg hl,dif_neg hu,Sum.elim_inl]
        exact Prod.ext rfl he
  right_inv x := by
    rcases x with i | (v | v)
    · simp
    · simp [v.property]
    · have hh : ¬ v.val.1 < v.val.2 := not_lt_of_ge v.property.le
      simp [cornerSwap,hh,v.property]

private theorem cornerGridStep_swap {v w : CornerGridVertex} (h : CornerGridStep v w) :
    CornerGridStep v.swap w.swap := by
  cases h
  · exact CornerGridStep.up _ _
  · exact CornerGridStep.right _ _

/-- Every oriented physical bond is preserved by reflecting both endpoints. -/
theorem isEdge_cornerSwap_iff (e : V N × V N) :
    CornerPhysical.IsEdge ((cornerSwap N e.1),(cornerSwap N e.2)) ↔ CornerPhysical.IsEdge e := by
  constructor
  · intro h
    exact cornerGridStep_swap h
  · intro h
    exact cornerGridStep_swap h

/-- The lower closed half's bonds. There are no bonds between two
distinct diagonal vertices, so reflection produces the disjoint other half. -/
noncomputable def cornerLowerEdges (N : ℕ) : Finset (V N × V N) :=
  (CornerPhysical.edges N).filter (fun e => e.1.2 ≤ e.1.1 ∧ e.2.2 ≤ e.2.1)

def cornerSwapEdges (N : ℕ) : (V N × V N) ≃ (V N × V N) :=
  Equiv.prodCongr (cornerSwap N) (cornerSwap N)

private theorem cornerGridStep_lower_upper {v w : CornerGridVertex} (h : CornerGridStep v w) :
    ((v.2 ≤ v.1 ∧ w.2 ≤ w.1) ∨ (v.1 ≤ v.2 ∧ w.1 ≤ w.2)) ∧
      ¬((v.2 ≤ v.1 ∧ w.2 ≤ w.1) ∧ (v.1 ≤ v.2 ∧ w.1 ≤ w.2)) := by
  cases h <;> simp <;> omega

private theorem mem_cornerLowerEdges_iff (e : V N × V N) :
    e ∈ cornerLowerEdges N ↔
      CornerPhysical.IsEdge e ∧ e.1.2 ≤ e.1.1 ∧ e.2.2 ≤ e.2.1 := by
  classical
  simp [cornerLowerEdges,CornerPhysical.edges]

private theorem mem_cornerUpperEdges_iff (e : V N × V N) :
    e ∈ (cornerLowerEdges N).map (cornerSwapEdges N).toEmbedding ↔
      CornerPhysical.IsEdge e ∧ e.1.1 ≤ e.1.2 ∧ e.2.1 ≤ e.2.2 := by
  classical
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    have h := (mem_cornerLowerEdges_iff f).mp hf
    exact ⟨(isEdge_cornerSwap_iff f).mpr h.1,h.2⟩
  · intro h
    refine Finset.mem_map.mpr ⟨cornerSwapEdges N e,?_ ,?_⟩
    · exact (mem_cornerLowerEdges_iff _).mpr ⟨(isEdge_cornerSwap_iff e).mpr h.1,h.2⟩
    · rfl

/-- The actual bond set is the disjoint union of a lower-half set and
its reflected copy. -/
theorem cornerEdges_diagonal_partition (N : ℕ) :
    CornerPhysical.edges N = cornerLowerEdges N ∪
      (cornerLowerEdges N).map (cornerSwapEdges N).toEmbedding := by
  classical
  ext e
  simp only [CornerPhysical.edges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  change CornerPhysical.IsEdge e ↔ e ∈ cornerLowerEdges N ∨
    e ∈ (cornerLowerEdges N).map (cornerSwapEdges N).toEmbedding
  rw [mem_cornerLowerEdges_iff,mem_cornerUpperEdges_iff]
  constructor
  · intro h
    rcases (cornerGridStep_lower_upper h).1 with hl | hu
    · exact Or.inl ⟨h,hl⟩
    · exact Or.inr ⟨h,hu⟩
  · exact fun h => h.elim And.left And.left

theorem cornerEdges_diagonal_disjoint (N : ℕ) :
    Disjoint (cornerLowerEdges N) ((cornerLowerEdges N).map (cornerSwapEdges N).toEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  rw [mem_cornerLowerEdges_iff] at he
  rw [mem_cornerUpperEdges_iff] at hf
  exact (cornerGridStep_lower_upper he.1).2 ⟨he.2,hf.2⟩

end CornerActualScan
end IsingInAField
