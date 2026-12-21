import IsingInAField.CriticalPrefixPartialTrace

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Number of occupied modes before the selected site in the actual
Jordan–Wigner order. -/
def criticalOccupiedBefore {L : ℕ} (j : Fin L) (s : Bits L) : ℕ :=
  ((Finset.univ.filter fun i => i < j ∧ s i = true) : Finset (Fin L)).card

def criticalOccupationFlip {L : ℕ} (j : Fin L) (s : Bits L) : Bits L :=
  Function.update s j (!s j)

/-- An actual Majorana flips one occupation, and its sign is exactly
the parity of the occupied Jordan–Wigner string. -/
theorem criticalMajorana_occupation_entry {L : ℕ} (j : Fin L) (y : Bool) (a s : Bits L) :
    criticalMajorana (j,y) a s = if a = criticalOccupationFlip j s then
      (-1 : ℂ)^criticalOccupiedBefore j s *
        (if y then if s j then -Complex.I else Complex.I else 1) else 0 := by
  classical
  rw [criticalMajorana_entries j y]
  by_cases h : a = criticalOccupationFlip j s
  · rw [if_pos h]
    subst a
    let c : ℂ := if y then if s j then -Complex.I else Complex.I else 1
    let F (i : Fin L) : ℂ := if i < j ∧ s i = true then -1 else 1
    have hprod : ∏ i : Fin L, F i = (-1 : ℂ)^criticalOccupiedBefore j s := by
      simp [F,criticalOccupiedBefore,Finset.prod_ite,Finset.prod_const]
    have hfactor (i : Fin L) :
        (if i < j then
          (if criticalOccupationFlip j s i = s i then (chainSpin (criticalOccupationFlip j s i) : ℂ)
            else 0)
          else if i = j then
            (if criticalOccupationFlip j s i = s i then 0 else c)
          else if criticalOccupationFlip j s i = s i then 1 else 0) =
          F i * (if i = j then c else 1) := by
      by_cases hi : i = j
      · subst i
        cases hj : s j <;> simp [criticalOccupationFlip,F,hj]
      · by_cases hlt : i < j
        · cases hs : s i <;>
            simp [criticalOccupationFlip,F,Function.update_of_ne hi,hi,hlt,chainSpin,hs]
        · simp [criticalOccupationFlip,F,Function.update_of_ne hi,hi,hlt]
    change (∏ i : Fin L, if i < j then
          (if criticalOccupationFlip j s i = s i then (chainSpin (criticalOccupationFlip j s i) : ℂ)
            else 0)
          else if i = j then
            (if criticalOccupationFlip j s i = s i then 0 else
              if y then if s i then -Complex.I else Complex.I else 1)
          else if criticalOccupationFlip j s i = s i then 1 else 0) = _
    have hh : (∏ i : Fin L, if i < j then
          (if criticalOccupationFlip j s i = s i then (chainSpin (criticalOccupationFlip j s i) : ℂ)
            else 0)
          else if i = j then
            (if criticalOccupationFlip j s i = s i then 0 else
              if y then if s i then -Complex.I else Complex.I else 1)
          else if criticalOccupationFlip j s i = s i then 1 else 0) =
        ∏ i : Fin L, F i * (if i = j then c else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j
      · simpa [hi,c] using hfactor j
      · simpa [hi] using hfactor i
    rw [hh,Finset.prod_mul_distrib,hprod,Finset.prod_ite_eq']
    simp [c]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ criticalOccupationFlip j s i :=
      not_forall.mp fun he => h (funext he)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change (if i < j then (if a i = s i then (chainSpin (a i) : ℂ) else 0)
      else if i = j then
        (if a i = s i then 0 else if y then if s i then -Complex.I else Complex.I else 1)
      else if a i = s i then 1 else 0) = _
    by_cases hj : i = j
    · subst i
      cases hs : s j <;> cases ha : a j <;> simp_all [criticalOccupationFlip]
    · have hn : a i ≠ s i := by simpa [criticalOccupationFlip, Function.update_of_ne hj] using hi
      by_cases hlt : i < j <;> simp [hj,hn,hlt]

end CornerActualScan
end IsingInAField
