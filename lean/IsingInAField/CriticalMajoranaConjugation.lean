import IsingInAField.CriticalMatrixCommutatorExp

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem majorana_row_weights_mul {L : ℕ}
    (M N : Matrix (Fin L) (Fin L) ℂ) (l : Fin L)
    (A : Fin L → Matrix (Bits L) (Bits L) ℂ) :
    (∑ k, M l k • ∑ j, N k j • A j) = ∑ j, (M*N) l j • A j := by
  simp_rw [Finset.smul_sum,smul_smul,Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

private theorem majorana_row_weights_one {L : ℕ} (l : Fin L)
    (A : Fin L → Matrix (Bits L) (Bits L) ℂ) :
    (∑ j, (1 : Matrix (Fin L) (Fin L) ℂ) l j • A j) = A l := by
  simp [Matrix.one_apply,ite_smul]

/-- Exact conjugation of a Majorana of flavor a by exp(t H(M)). -/
theorem criticalMajoranaHamiltonian_exp_conj_a {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ)
    (hM : M*M.transpose = 1) (l : Fin L) (t : ℂ) :
    let H := criticalMajoranaHamiltonian M
    NormedSpace.exp ℂ (t • H) * criticalMajorana (l,false) *
      NormedSpace.exp ℂ (-(t • H)) =
      Complex.cosh (2*t) • criticalMajorana (l,false) +
        (Complex.I * Complex.sinh (2*t)) • ∑ k, M l k • criticalMajorana (k,true) := by
  dsimp only
  let H := criticalMajoranaHamiltonian M
  let A := criticalMajorana (l,false)
  let B := Complex.I • ∑ k, M l k • criticalMajorana (k,true)
  have ha : H*A-A*H = (2 : ℂ) • B := by
    simpa only [H,A,B,smul_smul] using criticalMajoranaHamiltonian_comm_a M l
  have hb : H*B-B*H = (2 : ℂ) • A := by
    unfold B
    simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Matrix.mul_sum,Matrix.sum_mul,
      ← Finset.sum_sub_distrib]
    simp_rw [H,criticalMajoranaHamiltonian_comm_b,smul_comm (M l _) (-(2*Complex.I)),
      ← Finset.smul_sum]
    change Complex.I • (-(2*Complex.I) • ∑ k, M l k •
        ∑ j, M.transpose k j • criticalMajorana (j,false)) = _
    rw [majorana_row_weights_mul,hM,majorana_row_weights_one,smul_smul]
    congr 1
    calc
      Complex.I * -(2*Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  simpa only [H,A,B,smul_smul,mul_comm t 2,mul_comm (Complex.sinh (2*t)) Complex.I] using
    matrix_exp_conj_of_commutator_pair H A B t 2 ha hb

/-- Exact conjugation of a Majorana of flavor b by exp(t H(M)). -/
theorem criticalMajoranaHamiltonian_exp_conj_b {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ)
    (hM : M.transpose*M = 1) (l : Fin L) (t : ℂ) :
    let H := criticalMajoranaHamiltonian M
    NormedSpace.exp ℂ (t • H) * criticalMajorana (l,true) *
      NormedSpace.exp ℂ (-(t • H)) =
      Complex.cosh (2*t) • criticalMajorana (l,true) +
        (-Complex.I * Complex.sinh (2*t)) • ∑ j, M j l • criticalMajorana (j,false) := by
  dsimp only
  let H := criticalMajoranaHamiltonian M
  let A := criticalMajorana (l,true)
  let B := -Complex.I • ∑ j, M j l • criticalMajorana (j,false)
  have ha : H*A-A*H = (2 : ℂ) • B := by
    simpa only [H,A,B,smul_smul,mul_neg] using criticalMajoranaHamiltonian_comm_b M l
  have hb : H*B-B*H = (2 : ℂ) • A := by
    unfold B
    simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Matrix.mul_sum,Matrix.sum_mul,
      ← Finset.sum_sub_distrib]
    simp_rw [H,criticalMajoranaHamiltonian_comm_a,smul_comm (M _ l) (2*Complex.I),
      ← Finset.smul_sum]
    change -Complex.I • ((2*Complex.I) • ∑ j, M.transpose l j •
        ∑ k, M j k • criticalMajorana (k,true)) = _
    rw [majorana_row_weights_mul,hM,majorana_row_weights_one,smul_smul]
    congr 1
    calc
      -Complex.I * (2*Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  simpa only [H,A,B,smul_smul,mul_comm t 2,mul_comm (Complex.sinh (2*t)) (-Complex.I)] using
    matrix_exp_conj_of_commutator_pair H A B t 2 ha hb

end CornerActualScan
end IsingInAField
