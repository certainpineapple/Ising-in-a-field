import IsingInAField.CriticalPauliBasis

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Positive one-bit singular values of V in its Hadamard column basis. -/
noncomputable def criticalBitAmplitude (q : ℝ) (s : Bool) : ℝ :=
  Real.sqrt (1 + q * chainSpin s)

theorem criticalBitAmplitude_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (s : Bool) :
    0 < criticalBitAmplitude q s := by
  apply Real.sqrt_pos.2
  cases s <;> simp [chainSpin] <;> linarith

theorem criticalBitAmplitude_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (s : Bool) :
    criticalBitAmplitude q s ^ 2 = 1 + q * chainSpin s := by
  apply Real.sq_sqrt
  cases s <;> simp [chainSpin] <;> linarith

/-- The orthonormal local spin basis from the polar and Hadamard change of basis. -/
noncomputable def criticalBitRotation (q : ℝ) : Matrix Bool Bool ℝ :=
  criticalBitBasis q * criticalHadamard * diagonal (fun s => (criticalBitAmplitude q s)⁻¹)

private theorem criticalBitAmplitude_inv_mul {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    diagonal (fun s => (criticalBitAmplitude q s)⁻¹) *
        diagonal (criticalBitAmplitude q) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  rw [← (Matrix.diagonal_one : diagonal (1 : Bool → ℝ) = 1)]
  apply congrArg diagonal
  funext s
  exact inv_mul_cancel₀ (criticalBitAmplitude_pos hq₀ hq₁ s).ne'

theorem criticalBitRotation_factor {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    criticalBitBasis q = criticalBitRotation q * diagonal (criticalBitAmplitude q) *
      criticalHadamard := by
  unfold criticalBitRotation
  rw [Matrix.mul_assoc (criticalBitBasis q * criticalHadamard),
    criticalBitAmplitude_inv_mul hq₀ hq₁,mul_one,Matrix.mul_assoc,criticalHadamard_sq,mul_one]

theorem criticalBitRotation_orthogonal {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (criticalBitRotation q).transpose * criticalBitRotation q = 1 := by
  have hq₂ : q^2 ≤ 1 := by nlinarith [mul_nonneg hq₀ (sub_nonneg.mpr hq₁.le)]
  unfold criticalBitRotation
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,
    criticalHadamard_transpose]
  let D := diagonal (fun s => (criticalBitAmplitude q s)⁻¹)
  change (D * (criticalHadamard * (criticalBitBasis q).transpose)) *
    (criticalBitBasis q * criticalHadamard * D) = 1
  calc
    _ = D * (criticalHadamard * ((criticalBitBasis q).transpose * criticalBitBasis q) *
        criticalHadamard) * D := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [criticalHadamard_gram q hq₂]
      unfold D
      rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      rw [← (Matrix.diagonal_one : diagonal (1 : Bool → ℝ) = 1)]
      apply congrArg diagonal
      funext s
      change (criticalBitAmplitude q s)⁻¹ * (1 + q * chainSpin s) *
        (criticalBitAmplitude q s)⁻¹ = 1
      rw [← criticalBitAmplitude_sq hq₀ hq₁,pow_two,← mul_assoc,inv_mul_cancel₀
        (criticalBitAmplitude_pos hq₀ hq₁ s).ne',one_mul,mul_inv_cancel₀
        (criticalBitAmplitude_pos hq₀ hq₁ s).ne']

theorem criticalSquareBond_mem_Ioo :
    Real.exp (-2*criticalSquareCoupling) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  linarith [criticalSquareCoupling_pos]

theorem criticalBitAmplitude_exp (s : Bool) :
    let K := criticalSquareCoupling
    criticalBitAmplitude (Real.exp (-2*K)) s =
      (Real.sqrt (Real.cosh K))⁻¹ * Real.exp ((K/2) * chainSpin s) := by
  dsimp only
  let K := criticalSquareCoupling
  change criticalBitAmplitude (Real.exp (-2*K)) s =
      (Real.sqrt (Real.cosh K))⁻¹ * Real.exp ((K/2) * chainSpin s)
  have hs : 0 < Real.sqrt (Real.cosh K) := Real.sqrt_pos.2 (Real.cosh_pos K)
  have hx := criticalBitAmplitude_pos criticalSquareBond_mem_Ioo.1.le criticalSquareBond_mem_Ioo.2 s
  have hy : 0 < (Real.sqrt (Real.cosh K))⁻¹ * Real.exp ((K/2) * chainSpin s) := by positivity
  have hp : ((Real.sqrt (Real.cosh K))⁻¹ * Real.exp ((K/2) * chainSpin s))^2 =
      criticalBitAmplitude (Real.exp (-2*K)) s ^ 2 := by
    rw [criticalBitAmplitude_sq criticalSquareBond_mem_Ioo.1.le criticalSquareBond_mem_Ioo.2,
      criticalSquare_q_eq_tanh,criticalBit_gramDiagonal_exp,mul_pow,inv_pow,Real.sq_sqrt (Real.cosh_pos K).le,
      pow_two (Real.exp _),← Real.exp_add,
      show (K/2)*chainSpin s + (K/2)*chainSpin s = K * chainSpin s by ring,
      div_eq_mul_inv,mul_comm]
  nlinarith

end CornerActualScan
end IsingInAField
