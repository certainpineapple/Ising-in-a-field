import IsingInAField.CriticalFermionicReorder
import IsingInAField.CriticalMajoranaOccupation
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private def occ (s : Bool) : ZMod 2 := if s then 1 else 0

private theorem occ_flip {L : ℕ} (a : Bits L) (j i : Fin L) :
    occ (criticalOccupationFlip j a i) = occ (a i) + (if i=j then 1 else 0) := by
  by_cases h : i=j
  · subst i
    cases ha : a j <;> simp [criticalOccupationFlip,occ,ha] <;> decide
  · simp [criticalOccupationFlip,Function.update_of_ne h,h]

private theorem inv_count_eq {L : ℕ} (σ : Equiv.Perm (Fin L)) (a : Bits L) :
    (criticalOccupiedInversions σ a : ZMod 2) =
      ∑ i : Fin L, ∑ k : Fin L, if i<k ∧ σ k<σ i then occ (a i)*occ (a k) else 0 := by
  unfold criticalOccupiedInversions
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Finset.sum_filter,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  cases hi : a i <;> cases hk : a k <;> simp [occ,hi,hk]

private theorem before_eq {L : ℕ} (a : Bits L) (j : Fin L) :
    (criticalOccupiedBefore j a : ZMod 2) = ∑ i : Fin L, if i<j then occ (a i) else 0 := by
  unfold criticalOccupiedBefore
  rw [Finset.card_eq_sum_ones,Nat.cast_sum]
  simp only [Finset.sum_filter,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : a i <;> simp [occ,hi]

private theorem new_before_eq {L : ℕ} (σ : Equiv.Perm (Fin L)) (a : Bits L) (j : Fin L) :
    (criticalOccupiedBefore (σ j) (criticalReorderedBits σ a) : ZMod 2) =
      ∑ i : Fin L, if σ i<σ j then occ (a i) else 0 := by
  rw [before_eq]
  symm
  apply Fintype.sum_equiv σ
  intro i
  simp [criticalReorderedBits]

/-- Flipping one occupation changes the fermion-reordering parity by
exactly the change of its Jordan–Wigner prefix parity. -/
theorem criticalOccupiedInversions_flip_modTwo {L : ℕ} (σ : Equiv.Perm (Fin L)) (a : Bits L)
    (j : Fin L) :
    (criticalOccupiedInversions σ (criticalOccupationFlip j a) : ZMod 2) +
      criticalOccupiedInversions σ a =
      (criticalOccupiedBefore (σ j) (criticalReorderedBits σ a) : ZMod 2) +
        criticalOccupiedBefore j a := by
  rw [inv_count_eq,inv_count_eq,new_before_eq,before_eq,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  let f (i k : Fin L) : ZMod 2 :=
    if i<k ∧ σ k<σ i then if k=j then occ (a i) else 0 else 0
  let g (i k : Fin L) : ZMod 2 :=
    if i<k ∧ σ k<σ i then if i=j then occ (a k) else 0 else 0
  have he (i k : Fin L) :
      (if i<k ∧ σ k<σ i then occ (criticalOccupationFlip j a i)*occ (criticalOccupationFlip j a k) else 0) +
        (if i<k ∧ σ k<σ i then occ (a i)*occ (a k) else 0) = f i k + g i k := by
    by_cases h : i<k ∧ σ k<σ i
    · simp only [if_pos h,occ_flip]
      by_cases hi : i=j
      · have hk : k ≠ j := fun hk => h.1.ne (hi.trans hk.symm)
        subst i
        cases hia : a j <;> cases hka : a k <;>
          simp [h,f,g,occ_flip,hk,occ,hia,hka] <;> decide
      · by_cases hk : k=j
        · subst k
          cases hia : a i <;> cases hka : a j <;> simp [h,f,g,occ_flip,hi,occ,hia,hka] <;> decide
        · cases hia : a i <;> cases hka : a k <;> simp [h,f,g,occ_flip,hi,hk,occ,hia,hka] <;> decide
    · simp [h,f,g]
  simp_rw [← Finset.sum_add_distrib,he,Finset.sum_add_distrib]
  have hfi (i : Fin L) : (∑ k, f i k) = if i<j ∧ σ j<σ i then occ (a i) else 0 := by
    rw [Finset.sum_eq_single j]
    · simp [f]
    · intro k _ hk
      simp [f,hk]
    · simp
  have hgi (k : Fin L) : (∑ i, g i k) = if j<k ∧ σ k<σ j then occ (a k) else 0 := by
    rw [Finset.sum_eq_single j]
    · simp [g]
    · intro i _ hi
      simp [g,hi]
    · simp
  simp_rw [hfi]
  rw [Finset.sum_comm (f := g)]
  simp_rw [hgi,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases lt_trichotomy (σ i) (σ j) with h | h | h
    · simp [hij,h,not_lt_of_ge hij.le,not_lt_of_ge h.le,ZModModule.add_self]
    · exact False.elim (hij.ne (σ.injective h))
    · simp [hij,h,not_lt_of_ge hij.le,not_lt_of_ge h.le]
  · subst i
    simp
  · rcases lt_trichotomy (σ i) (σ j) with h | h | h
    · simp [hij,h,not_lt_of_ge hij.le,not_lt_of_ge h.le]
    · exact False.elim (hij.ne (σ.injective h).symm)
    · simp [hij,h,not_lt_of_ge hij.le,not_lt_of_ge h.le]

end CornerActualScan
end IsingInAField
