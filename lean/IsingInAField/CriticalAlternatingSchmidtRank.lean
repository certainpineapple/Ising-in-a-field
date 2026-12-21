import IsingInAField.CriticalSegmentInversionParity
import IsingInAField.CriticalFermionicCutRank

namespace IsingInAField
namespace CornerActualScan

private theorem criticalNegOne_pow_parity (k : ℕ) :
    (-1 : ℂ)^k = (-1 : ℂ)^(k : ZMod 2).val := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div k 2]
  rw [pow_add,pow_mul]
  norm_num

/-- For consecutive alternating segments, old site order is monotone in
segment label. A stable move of the even segments to the front inverts
only a complementary segment followed by a selected segment. -/
theorem criticalStableAlternating_inversion_iff {m p q : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (arc : Fin (p+q) → Fin (m+m))
    (hmono : Monotone arc)
    (hside : ∀ i, (σ i).val < p ↔ (arc i).val % 2 = 0)
    (hstable : ∀ i j, i < j → (((σ i).val < p) ↔ ((σ j).val < p)) → σ i < σ j)
    (i j : Fin (p+q)) :
    (i < j ∧ σ j < σ i) ↔ arc i < arc j ∧ (arc i).val % 2 = 1 ∧ (arc j).val % 2 = 0 := by
  constructor
  · rintro ⟨hij, hnew⟩
    have hneq : ¬ (((σ i).val < p) ↔ ((σ j).val < p)) :=
      fun h => (not_lt_of_ge (hstable i j hij h).le) hnew
    have hni : ¬ (σ i).val < p := by
      intro hi
      have hj : (σ j).val < p := lt_trans hnew hi
      exact hneq (iff_of_true hi hj)
    have hj : (σ j).val < p := by
      by_contra hn
      exact hneq (iff_of_false hni hn)
    have he : (arc j).val % 2 = 0 := (hside j).mp hj
    have ho : (arc i).val % 2 = 1 := by
      have hn : (arc i).val % 2 ≠ 0 := fun h => hni ((hside i).mpr h)
      omega
    have hne : arc i ≠ arc j := by
      intro h
      rw [h] at ho
      omega
    exact ⟨lt_of_le_of_ne (hmono hij.le) hne,ho,he⟩
  · rintro ⟨hij, ho, he⟩
    have hi : p ≤ (σ i).val := by
      apply Nat.le_of_not_gt
      intro h
      have := (hside i).mp h
      omega
    have hj := (hside j).mpr he
    refine ⟨lt_of_not_ge (fun h => (not_lt_of_ge (hmono h)) hij),?_⟩
    change (σ j).val < (σ i).val
    exact lt_of_lt_of_le hj hi

/-- The line-119 rank comparison for actual fermionic occupation
reordering and arbitrary consecutive alternating segment sizes. The
unsigned coefficients use the identical stable site ordering. -/
theorem criticalStableAlternating_schmidtRank_le {m p q : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (arc : Fin (p+q) → Fin (m+m))
    (hmono : Monotone arc)
    (hside : ∀ i, (σ i).val < p ↔ (arc i).val % 2 = 0)
    (hstable : ∀ i j, i < j → (((σ i).val < p) ↔ ((σ j).val < p)) → σ i < σ j)
    (w : Bits (p+q) → ℂ) :
    (criticalCutCoefficients p q ((criticalFermionicReorder σ).mulVec w)).rank ≤
      2^(2*m) * (criticalSpinCutCoefficients σ w).rank := by
  classical
  let t (a : Bits p) (b : Bits q) := (criticalReorderedBits σ).symm (Fin.append a b)
  let e (u : Fin m) : Fin (m+m) := ⟨2*u.val, by have := u.isLt; omega⟩
  let d (u : Fin m) : Fin (m+m) := ⟨2*u.val+1, by have := u.isLt; omega⟩
  let r (a : Bits p) (u : Fin m) := criticalSegmentParity arc (t a (fun _ => false)) (e u)
  let c (b : Bits q) (u : Fin m) := criticalSegmentParity arc (t (fun _ => false) b) (d u)
  let β (x y : Fin m → ZMod 2) (u : Fin (m+m)) :=
    if u.val%2=0 then x ⟨u.val/2,by have := u.isLt; omega⟩
    else y ⟨u.val/2,by have := u.isLt; omega⟩
  let crossing (u v : Fin (m+m)) : Bool := decide (u<v ∧ u.val%2=1 ∧ v.val%2=0)
  let z (x y : Fin m → ZMod 2) :=
    (-1 : ℂ)^((∑ u, ∑ v, if crossing u v then β x y u*β x y v else 0) : ZMod 2).val
  have hpart (a : Bits p) (b : Bits q) (u : Fin (m+m)) :
      criticalSegmentParity arc (t a b) u = β (r a) (c b) u := by
    by_cases hu : u.val%2=0
    · have he : e ⟨u.val/2,by have := u.isLt; omega⟩ = u :=
        Fin.ext (by change 2*(u.val/2)=u.val; omega)
      simp only [β,hu,if_true,r,he,criticalSegmentParity]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hσ : (σ i).val<p := (hside i).mpr (by rw [hi']; exact hu)
      let j : Fin p := ⟨(σ i).val,hσ⟩
      have hj : σ i = Fin.castAdd q j := Fin.ext rfl
      change (if Fin.append a b (σ i) then (1 : ZMod 2) else 0) =
        (if Fin.append a (fun _ => false) (σ i) then 1 else 0)
      rw [hj,Fin.append_left,Fin.append_left]
    · have hd : d ⟨u.val/2,by have := u.isLt; omega⟩ = u :=
        Fin.ext (by change 2*(u.val/2)+1=u.val; omega)
      simp only [β,hu,if_false,c,hd,criticalSegmentParity]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hσ : p ≤ (σ i).val := Nat.le_of_not_gt (fun h => hu (by rw [← hi']; exact (hside i).mp h))
      let j : Fin q := ⟨(σ i).val-p,by have := (σ i).isLt; omega⟩
      have hj : σ i = Fin.natAdd p j := Fin.ext (by change (σ i).val=p+((σ i).val-p); omega)
      change (if Fin.append a b (σ i) then (1 : ZMod 2) else 0) =
        (if Fin.append (fun _ => false) b (σ i) then 1 else 0)
      rw [hj,Fin.append_right,Fin.append_right]
  have hz (a b) : (-1 : ℂ)^criticalOccupiedInversions σ (t a b) = z (r a) (c b) := by
    rw [criticalNegOne_pow_parity,criticalOccupiedInversions_segment_parity σ arc crossing]
    · simp only [z,hpart]
    · intro i j
      simpa [crossing] using criticalStableAlternating_inversion_iff σ arc hmono hside hstable i j
  have H := criticalFermionicCut_rank_of_sectors σ w r c z hz
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_add,two_mul] using H

end CornerActualScan
end IsingInAField
