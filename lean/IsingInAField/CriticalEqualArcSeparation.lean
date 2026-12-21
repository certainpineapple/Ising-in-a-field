import IsingInAField.CriticalEqualArcGeometry

namespace IsingInAField
namespace CornerActualScan

/-- Original directed separation between a site in an even arc and one
in an odd arc, with the sign column minus row. -/
def criticalEqualArcSeparation {m n : ℕ} (a b : Fin m) (i j : Fin n) : ℤ :=
  (2*(b.val : ℤ)+1-2*a.val)*n+(j.val : ℤ)-i.val

theorem criticalEqualArcSeparation_geometry {m n : ℕ} (a b : Fin m) (i j : Fin n) :
    ((criticalEqualArcOldOrder m n
        (Fin.natAdd (m*n) (finProdFinEquiv (b,j)))).val : ℤ) -
      ((criticalEqualArcOldOrder m n
        (Fin.castAdd (m*n) (finProdFinEquiv (a,i)))).val : ℤ) =
      criticalEqualArcSeparation a b i j := by
  rw [criticalEqualArcOldOrder_odd,criticalEqualArcOldOrder_even]
  unfold criticalEqualArcSeparation
  push_cast
  ring

theorem criticalEqualArcSeparation_next {m n : ℕ} (a : Fin m) (i j : Fin n) :
    criticalEqualArcSeparation a a i.rev j = (i.val : ℤ)+j.val+1 := by
  unfold criticalEqualArcSeparation
  have hi : ((i.rev.val : ℤ)+i.val+1) = n := by
    exact_mod_cast (show i.rev.val+i.val+1=n by rw [Fin.val_rev]; have := i.isLt; omega)
  nlinarith

theorem criticalEqualArcSeparation_previous {m n : ℕ} (a b : Fin m)
    (h : a.val = b.val+1) (i j : Fin n) :
    criticalEqualArcSeparation a b i j.rev = -((i.val : ℤ)+j.val+1) := by
  unfold criticalEqualArcSeparation
  have hj : ((j.rev.val : ℤ)+j.val+1) = n := by
    exact_mod_cast (show j.rev.val+j.val+1=n by rw [Fin.val_rev]; have := j.isLt; omega)
  have h' : (a.val : ℤ) = (b.val : ℤ)+1 := by exact_mod_cast h
  rw [h']
  nlinarith

theorem criticalEqualArcSeparation_wrap {m n : ℕ} (a b : Fin m)
    (ha : a.val=0) (hb : b.val+1=m) (i j : Fin n) :
    criticalEqualArcSeparation a b i j.rev =
      ((m*n+m*n : ℕ) : ℤ)-((i.val : ℤ)+j.val+1) := by
  unfold criticalEqualArcSeparation
  have hj : ((j.rev.val : ℤ)+j.val+1) = n := by
    exact_mod_cast (show j.rev.val+j.val+1=n by rw [Fin.val_rev]; have := j.isLt; omega)
  have h₁ : (a.val : ℤ)=0 := by exact_mod_cast ha
  have h₂ : (b.val : ℤ)+1=m := by exact_mod_cast hb
  push_cast
  nlinarith

/-- Nonadjacent arcs keep both endpoint denominators at least the
common arc length, including separation across the wraparound seam. -/
theorem criticalEqualArcSeparation_nonadjacent {m n : ℕ} (a b : Fin m)
    (h₁ : a ≠ b) (h₂ : a.val ≠ b.val+1) (h₃ : a.val ≠ 0 ∨ b.val+1 ≠ m) (i j : Fin n) :
    let d := (criticalEqualArcSeparation a b i j).natAbs
    n ≤ d ∧ n ≤ m*n+m*n-d := by
  dsimp only
  let e : ℤ := 2*(b.val : ℤ)+1-2*a.val
  let w : ℤ := (j.val : ℤ)-i.val
  have hA : (a.val : ℤ) < m := by exact_mod_cast a.isLt
  have hB : (b.val : ℤ) < m := by exact_mod_cast b.isLt
  have hω₁ : -(n : ℤ) < w := by dsimp [w]; have := i.isLt; omega
  have hω₂ : w < n := by dsimp [w]; have := j.isLt; omega
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hab : a.val ≠ b.val := fun h => h₁ (Fin.ext h)
  have he : 3 ≤ e ∨ e ≤ -3 := by unfold e; omega
  have hfar₁ : e ≤ 2*(m : ℤ)-3 := by
    unfold e
    rcases h₃ with h | h <;> omega
  have hfar₂ : -(2*(m : ℤ)-3) ≤ e := by unfold e; omega
  rw [show criticalEqualArcSeparation a b i j = e*n+w by
    unfold criticalEqualArcSeparation e w
    ring]
  rcases he with he | he
  · have hpos : 0 ≤ e*n+w := by nlinarith
    have hval := Int.natAbs_of_nonneg hpos
    have hl : (n : ℤ) ≤ e*n+w := by nlinarith
    have hu : e*n+w+n ≤ (m : ℤ)*n+(m : ℤ)*n := by nlinarith
    have hlu : (e*n+w).natAbs+n ≤ m*n+m*n := by
      exact_mod_cast (show ((e*n+w).natAbs : ℤ)+n ≤ (m : ℤ)*n+(m : ℤ)*n by rw [hval]; exact hu)
    exact ⟨by exact_mod_cast (show (n : ℤ) ≤ (e*n+w).natAbs by rw [hval]; exact hl), by omega⟩
  · have hneg : 0 ≤ -(e*n+w) := by nlinarith
    have hval := Int.natAbs_of_nonneg hneg
    rw [Int.natAbs_neg] at hval
    have hl : (n : ℤ) ≤ -(e*n+w) := by nlinarith
    have hu : -(e*n+w)+n ≤ (m : ℤ)*n+(m : ℤ)*n := by nlinarith
    have hlu : (e*n+w).natAbs+n ≤ m*n+m*n := by
      exact_mod_cast (show ((e*n+w).natAbs : ℤ)+n ≤ (m : ℤ)*n+(m : ℤ)*n by rw [hval]; exact hu)
    exact ⟨by exact_mod_cast (show (n : ℤ) ≤ (e*n+w).natAbs by rw [hval]; exact hl), by omega⟩

end CornerActualScan
end IsingInAField
