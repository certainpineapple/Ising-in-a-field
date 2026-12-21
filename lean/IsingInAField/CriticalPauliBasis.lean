import IsingInAField.CriticalPeriodicLocalTrace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The original one-spin bond factor V, with its original row and column order. -/
noncomputable def criticalBitBasis (q : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a s => criticalLocalColumn q s a

def criticalPauliX : Matrix Bool Bool ℝ := Matrix.of fun a b => if a = b then 0 else 1

def criticalPauliZ : Matrix Bool Bool ℝ := diagonal chainSpin

/-- The real orthogonal change of basis interchanging X and Z. -/
noncomputable def criticalHadamard : Matrix Bool Bool ℝ :=
  Matrix.of fun a b => (Real.sqrt 2)⁻¹ * if a && b then -1 else 1

theorem criticalHadamard_transpose : criticalHadamard.transpose = criticalHadamard := by
  ext a b
  cases a <;> cases b <;> rfl

theorem criticalHadamard_sq : criticalHadamard * criticalHadamard = 1 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  ext a b
  cases a <;> cases b <;>
    simp [criticalHadamard,Matrix.mul_apply,Fintype.sum_bool,Matrix.one_apply] <;>
    field_simp

theorem criticalHadamard_X :
    criticalHadamard * criticalPauliX * criticalHadamard = criticalPauliZ := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  ext a b
  cases a <;> cases b <;>
    simp [criticalHadamard,criticalPauliX,criticalPauliZ,chainSpin,Matrix.mul_apply,
      Fintype.sum_bool] <;> field_simp

theorem criticalHadamard_Z :
    criticalHadamard * criticalPauliZ * criticalHadamard = criticalPauliX := by
  rw [← criticalHadamard_X]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc criticalHadamard criticalHadamard,criticalHadamard_sq,one_mul,
    mul_one]

theorem criticalBitBasis_gram (q : ℝ) (hq : q^2 ≤ 1) :
    (criticalBitBasis q).transpose * criticalBitBasis q = 1 + q • criticalPauliX := by
  ext a b
  cases a <;> cases b <;>
    simp [criticalBitBasis,criticalLocalColumn,criticalPauliX,Matrix.mul_apply,
      Fintype.sum_bool,Matrix.one_apply,smul_eq_mul,← pow_two,
      Real.sq_sqrt (sub_nonneg.mpr hq)]

theorem criticalBitBasis_tensor (L : ℕ) (q : ℝ) :
    cornerBitTensor (fun _ : Fin L => criticalBitBasis q) =
      cornerBasisMatrix L q (Real.sqrt (1-q^2)) := rfl

theorem criticalHadamard_gram (q : ℝ) (hq : q^2 ≤ 1) :
    criticalHadamard * ((criticalBitBasis q).transpose * criticalBitBasis q) *
      criticalHadamard = diagonal (fun s => 1 + q * chainSpin s) := by
  rw [criticalBitBasis_gram q hq, Matrix.mul_add,Matrix.add_mul,mul_one,
    criticalHadamard_sq,Matrix.mul_smul,Matrix.smul_mul,criticalHadamard_X]
  ext a b
  by_cases h : a = b
  · subst b
    simp [criticalPauliZ,Matrix.one_apply,smul_eq_mul]
  · simp [criticalPauliZ,Matrix.one_apply,Matrix.diagonal_apply,h,smul_eq_mul]

theorem criticalBit_gramDiagonal_exp (K : ℝ) (s : Bool) :
    1 + Real.tanh K * chainSpin s = Real.exp (K * chainSpin s) / Real.cosh K := by
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (eq_div_iff hc.ne').mpr
  cases s
  · change (1 + Real.sinh K / Real.cosh K * 1) * Real.cosh K = Real.exp (K * 1)
    rw [mul_one,mul_one,add_mul,one_mul,div_mul_cancel₀ _ hc.ne',Real.sinh_eq,Real.cosh_eq]
    ring
  · change (1 + Real.sinh K / Real.cosh K * (-1)) * Real.cosh K = Real.exp (K * (-1))
    rw [mul_neg_one,mul_neg_one,add_mul,one_mul,neg_mul,div_mul_cancel₀ _ hc.ne',
      Real.sinh_eq,Real.cosh_eq]
    ring

theorem criticalHadamard_conj_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H A : Matrix ι ι ℝ) (hH : H * H = 1) : H * (H * A * H) * H = A := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H H,hH,one_mul,mul_one]

theorem criticalHadamard_conj_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H A : Matrix ι ι ℝ) (hH : H * H = 1) :
    NormedSpace.exp ℝ (H * A * H) = H * NormedSpace.exp ℝ A * H := by
  let U : (Matrix ι ι ℝ)ˣ := ⟨H,H,hH,hH⟩
  exact Matrix.exp_units_conj ℝ U A

theorem critical_exp_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    NormedSpace.exp ℝ (diagonal v) = diagonal (fun i => Real.exp (v i)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  apply congrArg diagonal
  funext i
  exact (congrFun Real.exp_eq_exp_ℝ (v i)).symm

/-- At the isotropic critical coupling the bond Gram matrix is exactly the
one-spin Pauli exponential divided by the scalar cosh K. -/
theorem criticalBitBasis_gram_exp :
    let K := criticalSquareCoupling
    let V := criticalBitBasis (Real.exp (-2*K))
    V.transpose * V = (Real.cosh K)⁻¹ • NormedSpace.exp ℝ (K • criticalPauliX) := by
  dsimp only
  let K := criticalSquareCoupling
  let q := Real.exp (-2*K)
  have hq : q^2 ≤ 1 := by
    have h0 : 0 ≤ q := (Real.exp_pos _).le
    have h1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := criticalSquareCoupling_pos
      dsimp [K]
      linarith)
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  change (criticalBitBasis q).transpose * criticalBitBasis q =
    (Real.cosh K)⁻¹ • NormedSpace.exp ℝ (K • criticalPauliX)
  have hZ : K • criticalPauliZ = diagonal (fun s => K * chainSpin s) := by
    rw [criticalPauliZ, ← Matrix.diagonal_smul]
    rfl
  have hD : diagonal (fun s => 1 + q * chainSpin s) =
      (Real.cosh K)⁻¹ • NormedSpace.exp ℝ (K • criticalPauliZ) := by
    rw [hZ,critical_exp_diagonal,← Matrix.diagonal_smul]
    apply congrArg diagonal
    funext s
    change 1 + q * chainSpin s = (Real.cosh K)⁻¹ * Real.exp (K * chainSpin s)
    rw [show q = Real.tanh K from criticalSquare_q_eq_tanh,
      criticalBit_gramDiagonal_exp,div_eq_mul_inv,mul_comm]
  calc
    _ = criticalHadamard * (criticalHadamard *
          ((criticalBitBasis q).transpose * criticalBitBasis q) *
          criticalHadamard) * criticalHadamard :=
        (criticalHadamard_conj_conj _ _ criticalHadamard_sq).symm
    _ = _ := by
      rw [criticalHadamard_gram q hq,hD,Matrix.mul_smul,Matrix.smul_mul,
        ← criticalHadamard_conj_exp _ _ criticalHadamard_sq,
        Matrix.mul_smul,Matrix.smul_mul,criticalHadamard_Z]
end CornerActualScan
end IsingInAField
