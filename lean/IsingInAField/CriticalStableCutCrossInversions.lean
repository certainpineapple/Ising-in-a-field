import IsingInAField.CriticalSegmentInversionParity
import IsingInAField.CriticalFermionicCutRank

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- A genuine stable ordering is strictly increasing on each chosen
side, regardless of where its boundaries lie relative to the seam. -/
def criticalStableCut {p q : ℕ} (σ : Equiv.Perm (Fin (p+q))) : Prop :=
  ∀ i j, i < j → (((σ i).val < p) ↔ ((σ j).val < p)) → σ i < σ j

theorem criticalOccupationSign_pow_modTwo (k : ℕ) :
    (-1 : ℂ)^k = (-1 : ℂ)^(k : ZMod 2).val := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div k 2]
  rw [pow_add,pow_mul]
  norm_num

/-- The only possible inversion of a stable bipartition exchanges a
complementary site preceding a selected site in old coordinates. -/
theorem criticalStableCut_cross_iff {p q : ℕ} (σ : Equiv.Perm (Fin (p+q)))
    (h : criticalStableCut σ) (i j : Fin (p+q)) :
    (i<j ∧ σ j<σ i) ↔ (i<j ∧ p ≤ (σ i).val ∧ (σ j).val < p) := by
  constructor
  · rintro ⟨hij,hji⟩
    have hh : ¬ (((σ i).val < p) ↔ ((σ j).val < p)) :=
      fun hn => (not_lt_of_ge (h i j hij hn).le) hji
    have hi : ¬ (σ i).val < p := fun hp => hh (iff_of_true hp (lt_trans hji hp))
    have hj : (σ j).val < p := by
      by_contra hj
      exact hh (iff_of_false hi hj)
    exact ⟨hij,Nat.le_of_not_gt hi,hj⟩
  · rintro ⟨hij,hi,hj⟩
    refine ⟨hij,?_⟩
    change (σ j).val < (σ i).val
    exact lt_of_lt_of_le hj hi

/-- The actual inversion parity expressed in left/right configuration
coordinates; no assumption on size or relative place of the arcs. -/
theorem criticalStableCut_cross_inversionParity {p q : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (h : criticalStableCut σ) (a : Bits p) (b : Bits q) :
    (criticalOccupiedInversions σ ((criticalReorderedBits σ).symm (Fin.append a b)) : ZMod 2) =
      ∑ i : Fin p, ∑ j : Fin q, if σ.symm (Fin.natAdd p j) < σ.symm (Fin.castAdd q i)
        then (if a i then 1 else 0)*(if b j then 1 else 0) else 0 := by
  let t := (criticalReorderedBits σ).symm (Fin.append a b)
  let f (i j : Fin (p+q)) : ZMod 2 :=
    if i<j ∧ p ≤ (σ i).val ∧ (σ j).val < p then
      (if t i then 1 else 0)*(if t j then 1 else 0) else 0
  have hf (i j : Fin (p+q)) :
      (if i < j ∧ σ j < σ i ∧ t i = true ∧ t j = true then (1 : ZMod 2) else 0) =
        f i j := by
    simp only [← and_assoc,criticalStableCut_cross_iff σ h]
    cases hi : t i <;> cases hj : t j <;> simp [f,hi,hj,and_assoc]
  change (criticalOccupiedInversions σ t : ZMod 2) = _
  unfold criticalOccupiedInversions
  rw [Finset.card_eq_sum_ones,Nat.cast_sum]
  simp only [Finset.sum_filter,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [Fintype.sum_prod_type]
  simp_rw [hf]
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv.trans σ.symm
  have hleft (i : Fin p) : ∑ x, f (e (Sum.inl i)) (e x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hi : ¬ p ≤ (σ (e (Sum.inl i))).val := by
      simp [e,finSumFinEquiv_apply_left,not_le.mpr i.isLt]
    simp [f,hi]
  have hright (j : Fin q) :
      (∑ x, f (e (Sum.inr j)) (e x)) =
        ∑ i : Fin p, if σ.symm (Fin.natAdd p j) < σ.symm (Fin.castAdd q i)
          then (if b j then 1 else 0)*(if a i then 1 else 0) else 0 := by
    rw [Fintype.sum_sum_type]
    have hzero : (∑ j' : Fin q, f (e (Sum.inr j)) (e (Sum.inr j'))) = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hj' : ¬ (σ (e (Sum.inr j'))).val < p := by
        simp [e,finSumFinEquiv_apply_right]
      simp [f,hj']
    rw [hzero,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hj : p ≤ p+j.val := by omega
    simp [f,e,t,criticalReorderedBits,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
      Fin.append_left,Fin.append_right,hj,i.isLt]
  calc
    _ = ∑ x : Fin p ⊕ Fin q, ∑ y : Fin p ⊕ Fin q, f (e x) (e y) := by
      symm
      apply Fintype.sum_equiv e
      intro x
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [hleft,Finset.sum_const_zero,zero_add,hright,mul_comm]
      rw [Finset.sum_comm]

end CornerActualScan
end IsingInAField
