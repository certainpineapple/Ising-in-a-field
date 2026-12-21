import IsingInAField.CriticalArcDistanceCount



namespace IsingInAField
namespace CornerActualScan

/-- Membership in the actual fixed prefix of length m. -/
def criticalArcPrefix (m n : ℕ) (i : Fin (m+n)) : Bool := decide (i.val < m)

theorem criticalArcPrefix_boundary_card {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    letI : NeZero (m+n) := ⟨by omega⟩
    (criticalArcBoundary (criticalArcPrefix m n)).card = 2 := by
  classical
  letI : NeZero (m+n) := ⟨by omega⟩
  let a : Fin (m+n) := ⟨m-1,by omega⟩
  let b : Fin (m+n) := Fin.last (m+n-1) |>.cast (by omega)
  have hb : b.val+1 = m+n := by dsimp [b]; omega
  have ha : a.val+1 = m := by dsimp [a]; omega
  have hab : a ≠ b := by
    intro h
    rw [h] at ha
    omega
  have he : criticalArcBoundary (criticalArcPrefix m n) = {a,b} := by
    ext i
    have hi := i.isLt
    have hstep : (i+1).val = (i.val+1)%(m+n) := by
      simp [Fin.val_add,Fin.val_one,Nat.add_mod_mod]
    simp only [criticalArcBoundary,Finset.mem_filter,Finset.mem_univ,true_and,
      criticalArcPrefix,Finset.mem_insert,Finset.mem_singleton,hstep]
    by_cases hwrap : i.val+1 < m+n
    · rw [Nat.mod_eq_of_lt hwrap]
      have hne : i ≠ b := by intro h; rw [h] at hwrap; omega
      rw [or_iff_left hne]
      rw [show i=a ↔ i.val+1=m by
        constructor
        · rintro rfl; exact ha
        · intro h; exact Fin.ext (by omega)]
      by_cases h₁ : i.val<m <;> by_cases h₂ : i.val+1<m <;> simp [h₁,h₂] <;> omega
    · have hEq : i.val+1=m+n := by omega
      have hIB : i=b := Fin.ext (by omega)
      simp [hb,hIB,show ¬b.val<m by omega,hm]
  rw [he]
  simp [hab]

end CornerActualScan
end IsingInAField
