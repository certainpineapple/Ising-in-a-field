import IsingInAField.CriticalJordanWignerHamiltonian

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem commutator_mul_identity {R : Type*} [Ring R] (a b c : R) :
    a*b*c-c*(a*b) = a*(b*c+c*b)-(a*c+c*a)*b := by
  noncomm_ring

private theorem criticalMajorana_bilinear_comm_a {L : ℕ} (j k l : Fin L) :
    (criticalMajorana (j,false) * criticalMajorana (k,true)) * criticalMajorana (l,false) -
      criticalMajorana (l,false) * (criticalMajorana (j,false) * criticalMajorana (k,true)) =
      if j = l then -(2 : ℂ) • criticalMajorana (k,true) else 0 := by
  rw [commutator_mul_identity,criticalMajorana_anticommutator,criticalMajorana_anticommutator]
  by_cases hj : j = l <;>
    simp [Prod.mk.injEq,hj,Matrix.smul_mul,two_nsmul,two_smul,neg_smul,Matrix.add_mul]

private theorem criticalMajorana_bilinear_comm_b {L : ℕ} (j k l : Fin L) :
    (criticalMajorana (j,false) * criticalMajorana (k,true)) * criticalMajorana (l,true) -
      criticalMajorana (l,true) * (criticalMajorana (j,false) * criticalMajorana (k,true)) =
      if k = l then (2 : ℂ) • criticalMajorana (j,false) else 0 := by
  rw [commutator_mul_identity,criticalMajorana_anticommutator,criticalMajorana_anticommutator]
  by_cases hk : k = l <;>
    simp [Prod.mk.injEq,hk,Matrix.mul_smul,two_nsmul,two_smul,Matrix.mul_add]

private theorem criticalMajoranaHamiltonian_comm_expand {L : ℕ}
    (M : Matrix (Fin L) (Fin L) ℂ) (C : Matrix (Bits L) (Bits L) ℂ) :
    criticalMajoranaHamiltonian M * C - C * criticalMajoranaHamiltonian M =
      -Complex.I • ∑ j, ∑ k, M j k •
        ((criticalMajorana (j,false) * criticalMajorana (k,true)) * C -
          C * (criticalMajorana (j,false) * criticalMajorana (k,true))) := by
  unfold criticalMajoranaHamiltonian
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sum,Matrix.sum_mul,← smul_sub,
    ← Finset.sum_sub_distrib]

/-- Infinitesimal conjugation of a Majorana of flavor a by H(M). -/
theorem criticalMajoranaHamiltonian_comm_a {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ)
    (l : Fin L) :
    criticalMajoranaHamiltonian M * criticalMajorana (l,false) -
      criticalMajorana (l,false) * criticalMajoranaHamiltonian M =
      (2 * Complex.I) • ∑ k, M l k • criticalMajorana (k,true) := by
  rw [criticalMajoranaHamiltonian_comm_expand]
  simp_rw [criticalMajorana_bilinear_comm_a]
  rw [Finset.sum_eq_single l]
  · simp only [if_pos rfl,if_true,neg_smul,smul_neg,Finset.sum_neg_distrib,neg_neg]
    simp_rw [← smul_comm (2 : ℂ) (M l _),← Finset.smul_sum,smul_smul,mul_comm Complex.I 2]
  · intro j _ hj
    simp [hj]
  · simp

/-- Infinitesimal conjugation of a Majorana of flavor b by H(M). -/
theorem criticalMajoranaHamiltonian_comm_b {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ)
    (l : Fin L) :
    criticalMajoranaHamiltonian M * criticalMajorana (l,true) -
      criticalMajorana (l,true) * criticalMajoranaHamiltonian M =
      -(2 * Complex.I) • ∑ j, M j l • criticalMajorana (j,false) := by
  rw [criticalMajoranaHamiltonian_comm_expand]
  simp_rw [criticalMajorana_bilinear_comm_b]
  have hs (j : Fin L) :
      (∑ k, M j k • (if k = l then (2 : ℂ) • criticalMajorana (j,false) else 0)) =
      M j l • ((2 : ℂ) • criticalMajorana (j,false)) := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  simp_rw [hs,← smul_comm (2 : ℂ) (M _ l),← Finset.smul_sum,smul_smul,neg_mul,
    mul_comm Complex.I 2]

end CornerActualScan
end IsingInAField
