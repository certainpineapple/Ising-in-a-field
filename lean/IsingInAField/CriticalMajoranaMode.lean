import IsingInAField.CriticalMajoranaConjugation

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- A weighted momentum mode of the actual Majorana operators. -/
noncomputable def criticalMajoranaMode {L : ℕ} (f : Fin L → ℂ) (flavor : Bool) :
    Matrix (Bits L) (Bits L) ℂ :=
  ∑ j, f j • criticalMajorana (j,flavor)

private theorem criticalMajoranaMode_smul {L : ℕ} (z : ℂ) (f : Fin L → ℂ) (flavor : Bool) :
    criticalMajoranaMode (z • f) flavor = z • criticalMajoranaMode f flavor := by
  simp only [criticalMajoranaMode,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

private theorem criticalMajoranaMode_sum_mulVec {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ)
    (f : Fin L → ℂ) (b : Bool) :
    (∑ j, f j • ∑ k, M k j • criticalMajorana (k,b)) =
      criticalMajoranaMode (M.mulVec f) b := by
  simp only [criticalMajoranaMode,Matrix.mulVec,dotProduct]
  simp_rw [Finset.smul_sum,smul_smul,Finset.sum_smul,mul_comm (f _) (M _ _)]
  exact Finset.sum_comm

theorem criticalMajoranaMode_comm_a {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) (f : Fin L → ℂ) :
    criticalMajoranaHamiltonian M * criticalMajoranaMode f false -
      criticalMajoranaMode f false * criticalMajoranaHamiltonian M =
      (2*Complex.I) • criticalMajoranaMode (M.transpose.mulVec f) true := by
  conv_lhs => unfold criticalMajoranaMode
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← Finset.sum_sub_distrib,← smul_sub]
  simp_rw [criticalMajoranaHamiltonian_comm_a,smul_comm (f _) (2*Complex.I),← Finset.smul_sum]
  change (2*Complex.I) • (∑ j, f j • ∑ k, M.transpose k j • criticalMajorana (k,true)) = _
  rw [criticalMajoranaMode_sum_mulVec]

theorem criticalMajoranaMode_comm_b {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) (f : Fin L → ℂ) :
    criticalMajoranaHamiltonian M * criticalMajoranaMode f true -
      criticalMajoranaMode f true * criticalMajoranaHamiltonian M =
      -(2*Complex.I) • criticalMajoranaMode (M.mulVec f) false := by
  conv_lhs => unfold criticalMajoranaMode
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← Finset.sum_sub_distrib,← smul_sub]
  simp_rw [criticalMajoranaHamiltonian_comm_b,smul_comm (f _) (-(2*Complex.I)),← Finset.smul_sum]
  rw [criticalMajoranaMode_sum_mulVec]

/-- Exact two-flavor conjugation on a simultaneous mode of M and Mᵀ.
The rates may vanish; the phase u remains arbitrary subject to |u|=1. -/
theorem criticalMajoranaMode_exp_conj {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ)
    (f : Fin L → ℂ) (t r u : ℂ) (hu : u * star u = 1)
    (hT : M.transpose.mulVec f = (r*u) • f) (hM : M.mulVec f = (r*star u) • f) :
    let H := criticalMajoranaHamiltonian M
    let V := NormedSpace.exp ℂ (t • H)
    let W := NormedSpace.exp ℂ (-(t • H))
    let A := criticalMajoranaMode f false
    let B := criticalMajoranaMode f true
    V * A * W = Complex.cosh (t*(2*r)) • A +
          (Complex.I*u*Complex.sinh (t*(2*r))) • B ∧
    V * B * W = Complex.cosh (t*(2*r)) • B +
          (-Complex.I*star u*Complex.sinh (t*(2*r))) • A := by
  dsimp only
  let H := criticalMajoranaHamiltonian M
  let A := criticalMajoranaMode f false
  let B := criticalMajoranaMode f true
  have hAc : H*A-A*H = ((2*Complex.I)*(r*u)) • B := by
    unfold H A
    rw [criticalMajoranaMode_comm_a,hT,criticalMajoranaMode_smul,smul_smul]
  have hBc : H*B-B*H = (-(2*Complex.I)*(r*star u)) • A := by
    unfold H B
    rw [criticalMajoranaMode_comm_b,hM,criticalMajoranaMode_smul,smul_smul]
  have hp : (Complex.I*u) * (-(2*Complex.I)*(r*star u)) = 2*r := by
    calc
      _ = -(2*r*(Complex.I*Complex.I)*(u*star u)) := by ring
      _ = _ := by rw [Complex.I_mul_I,hu]; ring
  have hn : (-Complex.I*star u) * ((2*Complex.I)*(r*u)) = 2*r := by
    calc
      _ = -(2*r*(Complex.I*Complex.I)*(u*star u)) := by ring
      _ = _ := by rw [Complex.I_mul_I,hu]; ring
  have ha : H*A-A*H = (2*r) • ((Complex.I*u) • B) := by
    rw [hAc,smul_smul]
    congr 1
    ring
  have hb : H*((Complex.I*u) • B)-((Complex.I*u) • B)*H = (2*r) • A := by
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,hBc,smul_smul,hp]
  have hb' : H*B-B*H = (2*r) • ((-Complex.I*star u) • A) := by
    rw [hBc,smul_smul]
    congr 1
    ring
  have ha' : H*((-Complex.I*star u) • A)-((-Complex.I*star u) • A)*H = (2*r) • B := by
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,hAc,smul_smul,hn]
  refine ⟨?_,?_⟩
  · simpa only [H,A,B,smul_smul,mul_comm (Complex.cosh _),mul_comm (Complex.sinh _)] using
      matrix_exp_conj_of_commutator_pair H A ((Complex.I*u) • B) t (2*r) ha hb
  · simpa only [H,A,B,smul_smul,mul_comm (Complex.cosh _),mul_comm (Complex.sinh _)] using
      matrix_exp_conj_of_commutator_pair H B ((-Complex.I*star u) • A) t (2*r) hb' ha'

end CornerActualScan
end IsingInAField
