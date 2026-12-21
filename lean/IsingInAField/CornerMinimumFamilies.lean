import IsingInAField.CornerCutCost
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace IsingInAField

/-- A family of available strings achieving the finite odd-weight minimum.
The actual weights and feasible sets are those of the corner cut. -/
def IsMinimumCornerFamily (N : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ S ∈ F, S ⊆ Finset.range N) ∧
    oddFamilyWeight F = cornerFiniteMinimumWeight F.card N

/-- A family is downward closed when every subset of each of its strings
is also in the family. -/
def CornerFamilyDownwardClosed (F : Finset (Finset ℕ)) : Prop :=
  ∀ ⦃S T : Finset ℕ⦄, S ∈ F → T ⊆ S → T ∈ F

theorem oddSubsetWeight_strictMono : StrictMono oddSubsetWeight := by
  intro S T h
  unfold oddSubsetWeight
  obtain ⟨i,hi,his⟩ : ∃ i ∈ T, i ∉ S := by
    by_contra! h'
    exact (not_le_of_gt h) h'
  exact Finset.sum_lt_sum_of_subset h.le hi his (by omega) (fun _ _ _ => Nat.zero_le _)

private theorem oddFamilyWeight_erase_exchange {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hS : S ∈ F) (hT : T ∉ F) (hw : oddSubsetWeight T < oddSubsetWeight S) :
    oddFamilyWeight (insert T (F.erase S)) < oddFamilyWeight F := by
  unfold oddFamilyWeight
  rw [Finset.sum_insert (fun h => hT (Finset.mem_of_mem_erase h)),
    ← Finset.sum_erase_add _ _ hS]
  omega

/-- Every actual minimizing family is downward closed, even when strings
of the same odd weight are tied at the cutoff. -/
theorem IsMinimumCornerFamily.downwardClosed {N : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsMinimumCornerFamily N F) : CornerFamilyDownwardClosed F := by
  intro S T hS hTS
  by_contra hT
  have hne : T ≠ S := fun h => hT (h ▸ hS)
  let G := insert T (F.erase S)
  have hcard : G.card = F.card := by
    unfold G
    rw [Finset.card_insert_of_not_mem (fun h => hT (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hS]
  have hG : ∀ U ∈ G, U ⊆ Finset.range N := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hp
    · exact hTS.trans (hF.1 S hS)
    · exact hF.1 U (Finset.mem_of_mem_erase hp)
  have hmin := cornerFiniteMinimumWeight_le hG
  rw [hcard, ← hF.2] at hmin
  have hw := oddSubsetWeight_strictMono (show T < S from lt_of_le_of_ne hTS hne)
  exact (not_lt_of_ge hmin) (oddFamilyWeight_erase_exchange hS hT hw)

end IsingInAField
