import IsingInAField.CornerConeCycle
import IsingInAField.CriticalHilbertRankOneBound

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_path_sum {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (w : A → ℝ) (m : ℕ) (a : A) :
    ((M^m).mulVec w) a = ∑ p : Fin m → A,
      (∏ i : Fin m, M ((Fin.cons (α := fun _ : Fin (m+1) => A) a p) i.castSucc) ((Fin.cons (α := fun _ : Fin (m+1) => A) a p) i.succ)) *
        w ((Fin.cons (α := fun _ : Fin (m+1) => A) a p) (Fin.last m)) := by
  classical
  induction m generalizing a with
  | zero =>
    simp [Fintype.sum_unique,Fin.last_zero]
  | succ m ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct]
    simp_rw [ih,Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    symm
    apply Fintype.sum_equiv ((Fin.consEquiv fun _ : Fin (m+1) => A).symm)
    intro p
    simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fin.cons_self_tail]
    have hs (i : Fin m) : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
    have hl : Fin.last (m+1) = (Fin.last m).succ := Fin.ext rfl
    simp_rw [hs]
    rw [hl,Fin.cons_succ]
    simp only [Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero,Fin.tail,mul_assoc]
private theorem critical_mixed_cycle_last {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (w : A → ℝ) (m : ℕ) :
    (∑ p : Fin (m+1) → A, (∏ i : Fin m, M (p i.castSucc) (p i.succ)) *
      (w (p (Fin.last m))*w (p 0))) = dotProduct w ((M^m).mulVec w) := by
  classical
  rw [dotProduct]
  simp_rw [critical_path_sum,Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv ((Fin.consEquiv fun _ : Fin (m+1) => A).symm)
  intro p
  simp only [Fin.consEquiv_symm_apply]
  rw [Fin.cons_self_tail]
  ring

private theorem critical_coneNext_as_add {m : ℕ} (i : Fin (m+1)) :
    coneNext i = i+1 := by
  apply Fin.ext
  simp [coneNext,Fin.val_add,Fin.val_one, Nat.add_mod_mod]

/-- An arbitrary edge of a closed Hilbert path may be replaced by the
same rank-one factor. The sum is the quadratic form of the remaining power. -/
theorem critical_mixed_cycle_rankOne {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (w : A → ℝ) (m : ℕ) (r : Fin (m+1)) :
    (∑ p : Fin (m+1) → A, ∏ i : Fin (m+1),
      if i = r then w (p i)*w (p (coneNext i)) else M (p i) (p (coneNext i))) =
      dotProduct w ((M^m).mulVec w) := by
  classical
  let e : Equiv.Perm (Fin (m+1)) := Equiv.addRight (r-Fin.last m)
  have her : e (Fin.last m) = r := by simp [e,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  have hec (i : Fin (m+1)) : coneNext (e i) = e (coneNext i) := by
    simp [critical_coneNext_as_add,e,add_assoc,add_comm,add_left_comm]
  rw [← critical_mixed_cycle_last]
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl A))
  intro p
  rw [← e.prod_comp]
  simp only [Function.comp_def,Equiv.arrowCongr_apply,Equiv.symm_symm,Equiv.refl_apply,← hec]
  have hcond (i : Fin (m+1)) : e i = r ↔ i = Fin.last m := by rw [← her,e.injective.eq_iff]
  simp_rw [hcond]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hi : i.castSucc ≠ Fin.last m := by
      intro h
      have hh : i.val = m := congrArg Fin.val h
      omega
    rw [if_neg hi]
    have hh : coneNext i.castSucc = i.succ := by
      apply Fin.ext
      change (i.val+1)%(m+1)=i.val+1
      exact Nat.mod_eq_of_lt (by omega)
    rw [hec,hh]
  · rw [if_pos rfl]
    have hh : coneNext (Fin.last m) = 0 := by
      apply Fin.ext
      exact Nat.mod_self _
    rw [hec,hh]
  all_goals simp

end CornerActualScan
end IsingInAField
