import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- A top-r subset is defined by its ordering property only; an
arbitrary tie can be resolved inside the finite powerset. -/
theorem criticalFolding_exists_top_selection {I : Type*} [DecidableEq I]
    (p : I→ℝ) (S : Finset I) (r : ℕ) (hr : r≤S.card) :
    ∃ s : Finset I, s⊆S ∧ s.card=r ∧ ∀ i∈S, i∉s → ∀ j∈s, p i≤p j := by
  classical
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image (S.powersetCard r)
    (fun s => ∑ i ∈ s, p i) (Finset.powersetCard_nonempty.mpr hr)
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
  refine ⟨s,hsub,hcard,?_⟩
  intro i hi hi' j hj
  have hni : i ∉ s.erase j := fun h => hi' (Finset.mem_of_mem_erase h)
  have hk : insert i (s.erase j) ∈ S.powersetCard r := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.insert_subset hi ((Finset.erase_subset _ _).trans hsub),?_⟩
    rw [Finset.card_insert_of_not_mem hni,Finset.card_erase_add_one hj,hcard]
  have hh := hmax _ hk
  rw [Finset.sum_insert hni] at hh
  have he : (∑ a ∈ s, p a) = p j + ∑ a ∈ s.erase j, p a := by
    conv_lhs => rw [← Finset.insert_erase hj,Finset.sum_insert (Finset.not_mem_erase _ _)]
  linarith

end CornerActualScan
end IsingInAField
