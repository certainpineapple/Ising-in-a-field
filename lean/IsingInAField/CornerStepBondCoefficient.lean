import IsingInAField.CornerActiveBond

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {K : Type*} [CommRing K] {a c : ℕ → ℕ}

private theorem stepSpin_frontier (old new : Bits N) (ha : IsCornerCut a) (j : Fin N) :
    stepSpin a old new (finiteCornerCutPoint ha j) = old j := by
  unfold stepSpin
  rw [if_pos (old_cutPoint_visited ha j)]
  congr 1
  apply Fin.ext
  change cornerGridLayer (finiteCornerVal (finiteCornerCutPoint ha j)) = j.val
  rw [finiteCornerVal_cutPoint]
  exact (cornerLayerVertex_coordinates _ _ (ha.1 _)).1

private theorem stepSpin_incoming_eq (old new : Bits N) (hc : IsCornerCut c) (i : Fin N)
    (hnew : finiteCornerCutPoint hc i ∉ finiteCornerVisited N a) :
    stepSpin a old new (finiteCornerCutPoint hc i) = new i := by
  unfold stepSpin
  rw [if_neg hnew]
  congr 1
  apply Fin.ext
  change cornerGridLayer (finiteCornerVal (finiteCornerCutPoint hc i)) = i.val
  rw [finiteCornerVal_cutPoint]
  exact (cornerLayerVertex_coordinates _ _ (hc.1 _)).1

/-- For a compatible physical update, the entire old-row dependence is
the q-weight from the active bond. The remaining weight is the same
as the update's diagonal entry in its column. -/
theorem physicalScanStep_eval_spinBond (h : CornerFiniteMove N a c)
    (site : V N → Bool → K) (q : K) :
    ∃ i : Fin N, c i.val = a i.val+1 ∧
      (∀ j < N, j ≠ i.val → c j = a j) ∧
      ∀ x y : Bits N, eval (fun _ => 1)
        (physicalScanStep a c site (fun _ _ => cornerSpinBond q) x y) =
        if ∀ j : Fin N, j ≠ i → x j = y j then
          cornerSpinBond q (x i) (y i) *
            eval (fun _ => 1) (physicalScanStep a c site (fun _ _ => cornerSpinBond q) y y)
        else 0 := by
  classical
  obtain ⟨i,e,hi,hrest,hem,hends,hother⟩ := physicalScan_activeBond h
  obtain ⟨j,hc,hj,hrest',hnew',hvis'⟩ := h.visited_insert
  have hij : j = i := by
    apply Fin.ext
    by_contra! hn
    have he := hrest j.val j.isLt hn
    omega
  subst j
  let v := finiteCornerCutPoint hc i
  let E := SDiff.sdiff (finiteCornerVisitedEdges N c) (finiteCornerVisitedEdges N a)
  have he : e ∈ E := hem
  have hv : SDiff.sdiff (finiteCornerVisited N c) (finiteCornerVisited N a) = {v} := by
    rw [hvis']
    ext w
    by_cases hw : w = v <;> simp [hw,v,hnew']
  have hact (x y : Bits N) :
      cornerSpinBond q (stepSpin a x y e.1) (stepSpin a x y e.2) =
        cornerSpinBond q (x i) (y i) := by
    rcases hends with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
    · rw [h₁,h₂,stepSpin_frontier,stepSpin_incoming_eq x y hc i hnew']
    · rw [h₁,h₂,stepSpin_frontier,stepSpin_incoming_eq x y hc i hnew']
      simp [cornerSpinBond,eq_comm]
  have hnonact {x y : Bits N} (hxy : ∀ j : Fin N, j ≠ i → x j = y j)
      (f : V N × V N) (hf : f ∈ E.erase e) :
      cornerSpinBond q (stepSpin a x y f.1) (stepSpin a x y f.2) =
        cornerSpinBond q (stepSpin a y y f.1) (stepSpin a y y f.2) := by
    obtain ⟨j,hne,hf'⟩ := hother f (Finset.mem_of_mem_erase hf) (Finset.ne_of_mem_erase hf)
    rcases hf' with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩ <;>
      rw [h₁,h₂,stepSpin_frontier,stepSpin_frontier,
        stepSpin_incoming_eq x y hc i hnew',stepSpin_incoming_eq y y hc i hnew',hxy j hne]
  have hcond (x y : Bits N) :
      (∀ j : Fin N, a j.val = c j.val → x j = y j) ↔
        ∀ j : Fin N, j ≠ i → x j = y j := by
    constructor
    · intro hp j hj
      exact hp j (hrest _ j.isLt (fun hv => hj (Fin.ext hv))).symm
    · intro hp j hj
      apply hp j
      intro he
      subst j
      omega
  have heval (x y : Bits N) (hxy : ∀ j : Fin N, j ≠ i → x j = y j) :
      eval (fun _ => 1) (physicalScanStep a c site (fun _ _ => cornerSpinBond q) x y) =
        site v (y i) * ∏ f ∈ E, cornerSpinBond q (stepSpin a x y f.1) (stepSpin a x y f.2) := by
    rw [physicalScanStep, Matrix.of_apply, if_pos ((hcond x y).mpr hxy), hv, Finset.prod_singleton]
    change eval (fun _ => 1) ((CornerSeparated.siteActivity v (site v (stepSpin a x y v))
      (stepSpin a x y v)) * ∏ f ∈ E, C (cornerSpinBond q (stepSpin a x y f.1) (stepSpin a x y f.2))) = _
    rw [stepSpin_incoming_eq x y hc i hnew']
    by_cases hb : y i = true <;> simp [CornerSeparated.siteActivity,hb]
  refine ⟨i,hi,hrest,?_⟩
  intro x y
  by_cases hxy : ∀ j : Fin N, j ≠ i → x j = y j
  · rw [if_pos hxy, heval x y hxy, heval y y (fun _ _ => rfl)]
    rw [← Finset.prod_erase_mul E _ he, ← Finset.prod_erase_mul E _ he, hact x y, hact y y]
    have hprod := Finset.prod_congr rfl (hnonact hxy)
    rw [hprod]
    rw [show cornerSpinBond q (y i) (y i) = 1 by simp [cornerSpinBond], mul_one]
    ac_rfl
  · rw [physicalScanStep, Matrix.of_apply, if_neg (fun hn => hxy ((hcond x y).mp hn)), if_neg hxy,
      map_zero]

end CornerActualScan
end IsingInAField
