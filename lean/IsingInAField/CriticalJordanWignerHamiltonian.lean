import IsingInAField.CriticalMajorana

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The bilinear H(M) acting on the full spin space before a parity restriction. -/
noncomputable def criticalMajoranaHamiltonian {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Bits L) (Bits L) ℂ :=
  -Complex.I • ∑ j, ∑ k, M j k • (criticalMajorana (j,false) * criticalMajorana (k,true))

/-- The ordinary one-site shift with the wrap entry replaced by -η. -/
def criticalMajoranaShift (n : ℕ) (η : ℂ) : Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  Matrix.of fun j k => if j = criticalPeriodicSuccessor k then
    (if k = Fin.last (n+1) then -η else 1) else 0

private theorem criticalSuccessor_interior {n : ℕ} (j : Fin (n+1)) :
    criticalPeriodicSuccessor j.castSucc = j.succ := by
  apply Fin.ext
  change (j.val+1)%(n+2) = j.val+1
  exact Nat.mod_eq_of_lt (by have := j.isLt; omega)

private theorem criticalSuccessor_boundary (n : ℕ) :
    criticalPeriodicSuccessor (Fin.last (n+1)) = 0 := by
  apply Fin.ext
  change (n+1+1)%(n+2) = 0
  exact Nat.mod_self _

private theorem criticalMajorana_flavors_swap {L : ℕ} (j k : Fin L) :
    criticalMajorana (j,false) * criticalMajorana (k,true) =
      -(criticalMajorana (k,true) * criticalMajorana (j,false)) :=
  criticalMajorana_swap (by simp)

theorem criticalMajoranaHamiltonian_one (L : ℕ) :
    criticalMajoranaHamiltonian (1 : Matrix (Fin L) (Fin L) ℂ) =
      ∑ j, (criticalZSite j).map Complex.ofRealHom := by
  unfold criticalMajoranaHamiltonian
  have hs (j : Fin L) :
      (∑ k, (1 : Matrix (Fin L) (Fin L) ℂ) j k •
        (criticalMajorana (j,false) * criticalMajorana (k,true))) =
      criticalMajorana (j,false) * criticalMajorana (j,true) := by
    simp [Matrix.one_apply,ite_smul]
  simp_rw [hs,Finset.smul_sum,criticalMajorana_eq_ZSite]

private theorem criticalMajoranaHamiltonian_shift_expand (n : ℕ) (η : ℂ) :
    criticalMajoranaHamiltonian (-criticalMajoranaShift n η) =
      (∑ j : Fin (n+1),
        -Complex.I • (criticalMajorana (j.castSucc,true) * criticalMajorana (j.succ,false))) +
      (Complex.I * η) •
        (criticalMajorana (Fin.last (n+1),true) * criticalMajorana ((0 : Fin (n+2)),false)) := by
  unfold criticalMajoranaHamiltonian
  simp only [criticalMajoranaShift,Matrix.neg_apply,Matrix.of_apply]
  rw [Finset.sum_comm]
  have hs (k : Fin (n+2)) :
      (∑ j, -(if j = criticalPeriodicSuccessor k then
        (if k = Fin.last (n+1) then -η else 1) else 0) •
        (criticalMajorana (j,false) * criticalMajorana (k,true))) =
      -(if k = Fin.last (n+1) then -η else 1) •
        (criticalMajorana (criticalPeriodicSuccessor k,false) * criticalMajorana (k,true)) := by
    rw [Finset.sum_eq_single (criticalPeriodicSuccessor k)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp_rw [hs]
  rw [Fin.sum_univ_castSucc,smul_add,Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have hj : j.castSucc ≠ Fin.last (n+1) := Fin.castSucc_ne_last j
    simp only [if_neg hj,criticalSuccessor_interior,criticalMajorana_flavors_swap,
      neg_smul,one_smul,neg_neg]
  · simp only [if_pos rfl,neg_neg,criticalSuccessor_boundary,criticalMajorana_flavors_swap,
      smul_neg,smul_smul,neg_mul,neg_smul,if_true,mul_neg]

/-- The actual periodic Pauli coupling restricted on the left to parity η.
The identity keeps the complex Majorana operators defined on the full space. -/
theorem criticalMajoranaHamiltonian_shift_on_sector (n : ℕ) (η : ℂ)
    (E : Matrix (Bits (n+2)) (Bits (n+2)) ℂ) (hE : E * criticalSpinParity (n+2) = η • E) :
    E * criticalMajoranaHamiltonian (-criticalMajoranaShift n η) =
      E * (∑ j : Fin (n+2),
        (criticalXSite j).map Complex.ofRealHom *
          (criticalXSite (criticalPeriodicSuccessor j)).map Complex.ofRealHom) := by
  let f (j : Fin (n+2)) :=
    (criticalXSite j).map Complex.ofRealHom *
      (criticalXSite (criticalPeriodicSuccessor j)).map Complex.ofRealHom
  change _ = E * ∑ j, f j
  rw [criticalMajoranaHamiltonian_shift_expand,Fin.sum_univ_castSucc f,Matrix.mul_add,Matrix.mul_add]
  unfold f
  congr 1
  · apply congrArg (E * ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [criticalSuccessor_interior]
    exact criticalMajorana_eq_XX_interior j.castSucc j.succ rfl
  · rw [criticalSuccessor_boundary,← criticalMajorana_eq_XX_boundary]
    let B := criticalMajorana (Fin.last (n+1),true) * criticalMajorana ((0 : Fin (n+2)),false)
    change E * ((Complex.I * η) • B) = E * (Complex.I • (criticalSpinParity (n+2) * B))
    calc
      _ = Complex.I • ((η • E) * B) := by rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
      _ = _ := by rw [← hE,Matrix.mul_assoc,Matrix.mul_smul]

end CornerActualScan
end IsingInAField
