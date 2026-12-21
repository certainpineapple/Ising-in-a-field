import IsingInAField.CriticalMajoranaCommutator

open Matrix

namespace IsingInAField
namespace CornerActualScan

private theorem matrix_exp_intertwines {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y C : Matrix ι ι ℂ) (h : X*C = C*Y) :
    NormedSpace.exp ℂ X * C = C * NormedSpace.exp ℂ Y := by
  letI : SeminormedRing (Matrix ι ι ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  simp only [NormedSpace.exp_eq_tsum]
  rw [← (NormedSpace.expSeries_summable' (𝕂 := ℂ) X).tsum_mul_right C,
    ← (NormedSpace.expSeries_summable' (𝕂 := ℂ) Y).tsum_mul_left C]
  apply tsum_congr
  intro n
  rw [Matrix.smul_mul,Matrix.mul_smul]
  congr 1
  exact (show SemiconjBy C Y X from h.symm).pow_right n |>.symm

private theorem matrix_exp_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℂ) :
    NormedSpace.exp ℂ (d • (1 : Matrix ι ι ℂ)) = Complex.exp d • 1 := by
  rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,← Matrix.diagonal_smul,Matrix.exp_diagonal,
    Pi.exp_def]
  apply congrArg diagonal
  funext i
  simpa only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using
    (congrFun Complex.exp_eq_exp_ℂ d).symm

private theorem matrix_exp_mul_exp_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) : NormedSpace.exp ℂ X * NormedSpace.exp ℂ (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute ℂ X (-X) (Commute.refl X).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]

/-- A commutator eigenoperator is scaled by the corresponding exponential
under exact matrix conjugation. -/
theorem matrix_exp_conj_of_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H C : Matrix ι ι ℂ) (t d : ℂ) (h : H*C - C*H = d • C) :
    NormedSpace.exp ℂ (t • H) * C * NormedSpace.exp ℂ (-(t • H)) =
      Complex.exp (t*d) • C := by
  let X := t • H
  let D := (t*d) • (1 : Matrix ι ι ℂ)
  have he : H * C = C * H + d • C := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp h
  have hX : X*C = C*(X+D) := by
    simp only [X,D,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,mul_one,he,smul_add,
      smul_smul]
  have hXD : Commute X D := by
    change X * D = D * X
    simp [D,Matrix.mul_smul,Matrix.smul_mul]
  change NormedSpace.exp ℂ X * C * NormedSpace.exp ℂ (-X) = _
  rw [matrix_exp_intertwines _ _ _ hX,Matrix.exp_add_of_commute ℂ X D hXD,
    matrix_exp_smul_one,Matrix.mul_smul,mul_one,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,matrix_exp_mul_exp_neg,mul_one]

/-- Exact hyperbolic conjugation for a pair of operators interchanged by
the commutator with the same coefficient. -/
theorem matrix_exp_conj_of_commutator_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H A B : Matrix ι ι ℂ) (t d : ℂ)
    (ha : H*A-A*H = d • B) (hb : H*B-B*H = d • A) :
    NormedSpace.exp ℂ (t • H) * A * NormedSpace.exp ℂ (-(t • H)) =
      Complex.cosh (t*d) • A + Complex.sinh (t*d) • B := by
  have hplus : H*(A+B)-(A+B)*H = d • (A+B) := by
    rw [Matrix.mul_add,Matrix.add_mul,smul_add,add_comm (d • A)]
    abel_nf at ha hb ⊢
    rw [← ha,← hb]
    abel
  have hminus : H*(A-B)-(A-B)*H = -d • (A-B) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,neg_smul,smul_sub,neg_sub,← ha,← hb]
    abel
  have hp := matrix_exp_conj_of_commutator H (A+B) t d hplus
  have hm := matrix_exp_conj_of_commutator H (A-B) t (-d) hminus
  let P := NormedSpace.exp ℂ (t • H)
  let Q := NormedSpace.exp ℂ (-(t • H))
  change P * A * Q = _
  calc
    _ = (2 : ℂ)⁻¹ • (P*(A+B)*Q + P*(A-B)*Q) := by
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul]
      module
    _ = _ := by
      rw [show P*(A+B)*Q = _ from hp,show P*(A-B)*Q = _ from hm,
        mul_neg,Complex.cosh,Complex.sinh]
      module

end CornerActualScan
end IsingInAField
