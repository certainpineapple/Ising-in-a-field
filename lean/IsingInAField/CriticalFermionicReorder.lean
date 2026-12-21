import IsingInAField.CriticalMajoranaTrace
import Mathlib.Data.Matrix.Basis

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Number of inverted pairs of occupied fermion modes in the given
new ordering of the old site labels. -/
def criticalOccupiedInversions {L : ℕ} (σ : Equiv.Perm (Fin L)) (a : Bits L) : ℕ :=
  (Finset.univ.filter (fun p : Fin L × Fin L =>
    p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ a p.1 = true ∧ a p.2 = true)).card

/-- The configuration in the new ordering, with occupation labels unchanged. -/
def criticalReorderedBits {L : ℕ} (σ : Equiv.Perm (Fin L)) : Equiv.Perm (Bits L) where
  toFun a := a ∘ σ.symm
  invFun a := a ∘ σ
  left_inv a := by funext j; simp
  right_inv a := by funext j; simp

/-- The actual signed configuration permutation for reordering fermions. -/
noncomputable def criticalFermionicReorder {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    Matrix (Bits L) (Bits L) ℂ :=
  Matrix.of fun a b => if a = criticalReorderedBits σ b then
    (-1 : ℂ)^criticalOccupiedInversions σ b else 0

theorem criticalFermionicReorder_unitary {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    (criticalFermionicReorder σ).conjTranspose * criticalFermionicReorder σ = 1 := by
  classical
  ext a b
  simp only [criticalFermionicReorder,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  rw [Finset.sum_eq_single (criticalReorderedBits σ a)]
  · simp only [if_pos rfl,star_pow,star_neg,star_one,
      (criticalReorderedBits σ).apply_eq_iff_eq,Matrix.one_apply]
    by_cases h : a = b
    · subst b
      simp [← mul_pow]
    · simp [h]
  · intro j _ hj
    rw [if_neg hj,star_zero,zero_mul]
  · simp

/-- A prefix reordering has no occupied inversions, so it acts as the
identity in the original occupation coordinates. -/
theorem criticalFermionicReorder_refl (L : ℕ) :
    criticalFermionicReorder (Equiv.refl (Fin L)) = 1 := by
  ext a b
  have h : criticalOccupiedInversions (Equiv.refl (Fin L)) b = 0 := by
    unfold criticalOccupiedInversions
    apply Finset.card_eq_zero.mpr
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.refl_apply,Finset.not_mem_empty,
      iff_false]
    exact fun hp => (not_lt_of_ge hp.1.le) hp.2.1
  simp [criticalFermionicReorder,h,criticalReorderedBits,Matrix.one_apply]

end CornerActualScan
end IsingInAField
