import IsingInAField.LeeYangMerge

/-! Iteration of contractions for distinct tagged edge ends. -/

namespace IsingInAField

variable {E V P : Type*} [DecidableEq V] [DecidableEq P]

/-- Original vertices together with incidence variables not yet contracted. -/
def portRegion (U : Finset V) (separate : Finset P) : Finset (V ⊕ P) :=
  U.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ separate.map ⟨Sum.inr, Sum.inr_injective⟩

@[simp] theorem inl_mem_portRegion (U : Finset V) (separate : Finset P) (v : V) :
    Sum.inl v ∈ portRegion U separate ↔ v ∈ U := by
  simp [portRegion, Finset.mem_map]

@[simp] theorem inr_mem_portRegion (U : Finset V) (separate : Finset P) (p : P) :
    Sum.inr p ∈ portRegion U separate ↔ p ∈ separate := by
  simp [portRegion, Finset.mem_map]

private theorem portRegion_insert (U : Finset V) (separate : Finset P) (p : P) :
    portRegion U (insert p separate) = insert (Sum.inr p) (portRegion U separate) := by
  ext t
  cases t <;> simp

/-- An uncontracted edge end carries its own variable. A contracted edge end
carries the variable of its original vertex. -/
def portVertex (original : P → V) (separate : Finset P) (p : P) : V ⊕ P :=
  if p ∈ separate then Sum.inr p else Sum.inl (original p)

/-- Successively contract all tagged incidence variables into their original vertices. -/
theorem indexedDiskStable_contract_ports
    (edges : Finset E) (source target : E → P) (q : E → ℂ)
    (original : P → V) (U : Finset V) (separate : Finset P) :
    (∀ p ∈ separate, original p ∈ U) →
    IndexedDiskStable edges (portVertex original separate ∘ source)
      (portVertex original separate ∘ target) q (portRegion U separate) →
    IndexedDiskStable edges (Sum.inl ∘ original ∘ source : E → V ⊕ P)
      (Sum.inl ∘ original ∘ target) q (U.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  induction separate using Finset.induction_on with
  | empty =>
    intro _ h
    simpa [portVertex, portRegion, Function.comp_def] using h
  | @insert p separate hp ih =>
    intro horig h
    let a : V ⊕ P := Sum.inl (original p)
    let b : V ⊕ P := Sum.inr p
    let free := (portRegion U separate).erase a
    have haU : a ∈ portRegion U separate :=
      (inl_mem_portRegion U separate (original p)).mpr
        (horig p (Finset.mem_insert_self p separate))
    have hreg : insert a free = portRegion U separate := Finset.insert_erase haU
    have hbU : b ∉ portRegion U separate :=
      fun hb => hp ((inr_mem_portRegion U separate p).mp hb)
    have ha : a ∉ free := Finset.not_mem_erase _ _
    have hb : b ∉ free := fun hmem => hbU (Finset.mem_of_mem_erase hmem)
    have hab : a ≠ b := by simp [a, b]
    have hbefore : insert b (insert a free) = portRegion U (insert p separate) := by
      rw [hreg, portRegion_insert]
    rw [← hbefore] at h
    have hnew := indexedDiskStable_merge edges
      (portVertex original (insert p separate) ∘ source)
      (portVertex original (insert p separate) ∘ target)
      q free ha hb hab h
    have hport : mergeActivityVertex a b ∘ portVertex original (insert p separate) =
        portVertex original separate := by
      funext d
      by_cases hd : d = p
      · subst d
        simp [Function.comp_def, portVertex, mergeActivityVertex, a, b, hp]
      · by_cases hdS : d ∈ separate <;>
          simp [Function.comp_def, portVertex, mergeActivityVertex, a, b, hd, hdS]
    rw [hreg, ← Function.comp_assoc, ← Function.comp_assoc, hport] at hnew
    exact ih (fun d hd => horig d (Finset.mem_insert_of_mem hd)) hnew

end IsingInAField
