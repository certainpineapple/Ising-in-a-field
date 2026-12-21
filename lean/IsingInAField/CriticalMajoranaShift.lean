import IsingInAField.CriticalJordanWignerHamiltonian
import Mathlib.Logic.Equiv.Fin.Rotate

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalSuccessor_eq_rotate (n : ℕ) (j : Fin (n+2)) :
    criticalPeriodicSuccessor j = finRotate (n+2) j := by
  rw [finRotate_succ_apply]
  rfl

private theorem criticalSuccessor_injective (n : ℕ) :
    Function.Injective (criticalPeriodicSuccessor (L := n+2)) := by
  intro a b h
  apply (finRotate (n+2)).injective
  simpa only [criticalSuccessor_eq_rotate] using h

private theorem criticalSuccessor_surjective (n : ℕ) :
    Function.Surjective (criticalPeriodicSuccessor (L := n+2)) := by
  intro a
  obtain ⟨b,h⟩ := (finRotate (n+2)).surjective a
  exact ⟨b,(criticalSuccessor_eq_rotate n b).trans h⟩

private theorem criticalMajoranaShift_apply_mulVec (n : ℕ) (η : ℂ)
    (v : Fin (n+2) → ℂ) (k : Fin (n+2)) :
    (criticalMajoranaShift n η).mulVec v (criticalPeriodicSuccessor k) =
      (if k = Fin.last (n+1) then -η else 1) * v k := by
  unfold Matrix.mulVec dotProduct
  simp only [criticalMajoranaShift,Matrix.of_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have h : criticalPeriodicSuccessor k ≠ criticalPeriodicSuccessor j :=
      fun eq => hj ((criticalSuccessor_injective n eq).symm)
    simp [h]
  · simp

/-- The twisted cyclic shift preserves the ordinary bilinear form when η²=1. -/
theorem criticalMajoranaShift_transpose_mul (n : ℕ) (η : ℂ) (hη : η^2 = 1) :
    (criticalMajoranaShift n η).transpose * criticalMajoranaShift n η = 1 := by
  ext j k
  simp only [Matrix.mul_apply,Matrix.transpose_apply,criticalMajoranaShift,Matrix.of_apply]
  rw [Finset.sum_eq_single (criticalPeriodicSuccessor j)]
  · by_cases hjk : j = k
    · subst k
      by_cases hj : j = Fin.last (n+1) <;> simp [hj,← pow_two,hη,Matrix.one_apply]
    · have h : criticalPeriodicSuccessor j ≠ criticalPeriodicSuccessor k :=
        fun eq => hjk (criticalSuccessor_injective n eq)
      simp [h,hjk,Matrix.one_apply]
  · intro i _ hi
    simp [hi]
  · simp

/-- The paper's momentum mode on the actual twisted finite shift, with
z=exp(iθ). The condition z^L=-η includes both parity grids. -/
theorem criticalMajoranaShift_momentum (n : ℕ) (η z : ℂ) (hz : z ≠ 0)
    (hη : η^2 = 1) (hgrid : z^(n+2) = -η) :
    (criticalMajoranaShift n η).mulVec (fun j => z ^ j.val) =
      z⁻¹ • (fun j => z ^ j.val) := by
  funext j
  obtain ⟨k,rfl⟩ := criticalSuccessor_surjective n j
  rw [criticalMajoranaShift_apply_mulVec]
  change (if k = Fin.last (n+1) then -η else 1) * z ^ k.val =
    z⁻¹ * z ^ (criticalPeriodicSuccessor k).val
  by_cases hk : k = Fin.last (n+1)
  · subst k
    have h0 : (criticalPeriodicSuccessor (Fin.last (n+1))).val = 0 := Nat.mod_self _
    rw [if_pos rfl,h0,pow_zero,mul_one,Fin.val_last,← one_div z]
    apply (eq_div_iff hz).2
    rw [mul_assoc,← pow_succ,hgrid,neg_mul_neg,← pow_two,hη]
  · have hlt : k.val + 1 < n+2 := by
      have hk' : k.val ≠ n+1 := fun heq => hk (Fin.ext heq)
      have := k.isLt
      omega
    rw [if_neg hk,one_mul,show (criticalPeriodicSuccessor k).val = k.val+1 from Nat.mod_eq_of_lt hlt,
      pow_succ',← mul_assoc,inv_mul_cancel₀ hz,one_mul]

end CornerActualScan
end IsingInAField
