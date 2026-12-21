import IsingInAField.CriticalEqualArcSeparation
import IsingInAField.CriticalPhaseSampledPeriod

open Matrix Complex

namespace IsingInAField
namespace CornerActualScan

/-- Positive displacement from an even arc to an odd arc along the
cyclic positive direction, measured in entire arcs. -/
def criticalEqualArcOffset {m : ℕ} (a b : Fin m) : ℕ :=
  if a.val ≤ b.val then 2*(b.val-a.val)+1 else 2*(m+b.val-a.val)+1

theorem criticalEqualArcOffset_bounds {m : ℕ} (a b : Fin m) :
    1 ≤ criticalEqualArcOffset a b ∧ criticalEqualArcOffset a b < 2*m := by
  have h₀ := a.isLt
  have h₁ := b.isLt
  unfold criticalEqualArcOffset
  split <;> omega

/-- A pair of equal arcs has two explicit endpoint distances. The
additional nonnegative multiples of n count the intervening arcs. -/
theorem criticalEqualArcOffset_distances {m n : ℕ} (a b : Fin m) (i j : Fin n) :
    let e := criticalEqualArcOffset a b
    let L := m*n+m*n
    let d : ℤ := (e : ℤ)*n+j.val-i.val
    let r := criticalEqualArcSeparation a b i j
    0 < d ∧ d < L ∧
      d = if a.val ≤ b.val then r else r+L := by
  let e := criticalEqualArcOffset a b
  have he := criticalEqualArcOffset_bounds a b
  have hn : (0 : ℤ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  have he₀ : (1 : ℤ) ≤ e := by exact_mod_cast he.1
  have he₁ : (e : ℤ)+1 ≤ 2*(m : ℤ) := by exact_mod_cast (Nat.succ_le_of_lt he.2)
  have h₀ : (n : ℤ) ≤ e*n := by simpa using mul_le_mul_of_nonneg_right he₀ hn.le
  have h₁ : ((e : ℤ)+1)*n ≤ (2*(m : ℤ))*n := mul_le_mul_of_nonneg_right he₁ hn.le
  dsimp only
  change 0 < (e : ℤ)*n+j.val-i.val ∧ _ < _ ∧ _
  refine ⟨by omega, ?_,?_⟩
  · push_cast
    nlinarith
  · unfold criticalEqualArcOffset criticalEqualArcSeparation
    split
    · push_cast [Nat.cast_sub (by assumption : a.val ≤ b.val)]
      ring
    · rename_i h
      push_cast [Nat.cast_sub (by have := a.isLt; omega : a.val ≤ m+b.val)]
      ring

/-- Actual entry formula for the fermionically reordered alternating
cut, with the exact seam sign and positive directed separation. -/
theorem criticalEqualArcCross_entry {m n : ℕ} (a b : Fin m) (i j : Fin n) :
    let L := m*n+m*n
    let d : ℤ := (criticalEqualArcOffset a b : ℤ)*n+j.val-i.val
    let ε : ℝ := if a.val ≤ b.val then 1 else -1
    (criticalEqualArcCross m n (a,i) (b,j) : ℂ) =
      (ε : ℂ) * (((1/((L : ℝ)*Real.sin (Real.pi*(d : ℝ)/(L : ℝ))) : ℝ) : ℂ) -
        criticalPhaseSampledRemainder L ((L : ℤ)-d)) := by
  let L := m*n+m*n
  let r := criticalEqualArcSeparation a b i j
  let d : ℤ := (criticalEqualArcOffset a b : ℤ)*n+j.val-i.val
  let I := criticalEqualArcOldOrder m n (Fin.castAdd (m*n) (finProdFinEquiv (a,i)))
  let J := criticalEqualArcOldOrder m n (Fin.natAdd (m*n) (finProdFinEquiv (b,j)))
  have hL : 0 < L := Nat.zero_lt_of_lt I.isLt
  have hr : (J.val : ℤ)-I.val = r := criticalEqualArcSeparation_geometry a b i j
  have hne : I ≠ J := by
    intro h
    have he := congrArg Fin.val ((criticalEqualArcOldOrder m n).injective h)
    have hi := (finProdFinEquiv (a,i)).isLt
    change (finProdFinEquiv (a,i)).val = m*n+(finProdFinEquiv (b,j)).val at he
    omega
  change (criticalPhaseMatrix L true I J : ℂ) = _
  rw [criticalPhaseMatrix_entry_split I J hne]
  have hr' : (I.val : ℤ)-J.val = -r := by omega
  have hR : (I.val : ℝ)-J.val = -(r : ℝ) := by exact_mod_cast hr'
  rw [hr',hR]
  change -((L : ℂ)*(Real.sin ((-(r : ℝ))*Real.pi/(L : ℝ)) : ℂ))⁻¹ +
      criticalPhaseSampledRemainder L (-r) =
    ((if a.val ≤ b.val then 1 else -1 : ℝ) : ℂ) *
      (((1/((L : ℝ)*Real.sin (Real.pi*(d : ℝ)/(L : ℝ))) : ℝ) : ℂ) -
        criticalPhaseSampledRemainder L ((L : ℤ)-d))
  have h := criticalEqualArcOffset_distances a b i j
  change 0 < d ∧ d < L ∧ d = (if a.val ≤ b.val then r else r+L) at h
  have hπ₀ : Real.sin (-(r : ℝ)*Real.pi/(L : ℝ)) =
      -Real.sin (Real.pi*(r : ℝ)/(L : ℝ)) := by
    rw [← Real.sin_neg]
    congr 1
    ring
  rw [hπ₀,ofReal_neg,mul_neg,inv_neg,neg_neg]
  have hP := criticalPhaseSampledRemainder_add_period hL (-r)
  by_cases ha : a.val ≤ b.val
  · have hd : d = r := by simpa only [if_pos ha] using h.2.2
    rw [hd,if_pos ha,ofReal_one,one_mul]
    have hS : criticalPhaseSampledRemainder L (-r) =
        -criticalPhaseSampledRemainder L ((L : ℤ)-r) := by
      rw [show (L : ℤ)-r=-r+L by ring,hP,neg_neg]
    rw [hS,sub_eq_add_neg]
    push_cast
    simp [one_div,sub_eq_add_neg]
  · have hd : d = r+(L : ℤ) := by simpa only [if_neg ha] using h.2.2
    have hdL : (L : ℤ)-d = -r := by rw [hd]; ring
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have hSin : Real.sin (Real.pi*(d : ℝ)/(L : ℝ)) =
        -Real.sin (Real.pi*(r : ℝ)/(L : ℝ)) := by
      rw [hd,Int.cast_add,Int.cast_natCast,mul_add,add_div, mul_div_cancel_right₀ _ hLR.ne',Real.sin_add_pi]
    rw [if_neg ha,hdL,hSin]
    push_cast
    simp [one_div,sub_eq_add_neg]
    unfold L
    push_cast
    ring

end CornerActualScan
end IsingInAField
