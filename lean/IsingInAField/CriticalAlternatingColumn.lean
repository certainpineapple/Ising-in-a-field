import IsingInAField.CriticalPeriodicLocalTrace

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The periodic variational vector in the original site basis. An
even zero-based index contributes A, an odd index its adjoint. -/
noncomputable def criticalAlternatingTrial {D : ℕ}
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) (a : Bits (2*k)) : ℂ :=
  Matrix.trace (scanMatrixProduct (2*k) (fun i => if i.val % 2=0 then A (a i) else (A (a i))ᴴ))

/-- Matrix pencil A(v_s) in the same orientation as the local W tensor. -/
noncomputable def criticalTrialPencil {D : ℕ} (q : ℝ) (s : Bool)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ b : Bool, (criticalLocalColumn q s b : ℂ) • A b

/-- The norm-transfer operator E_A (bar is entrywise conjugation). -/
noncomputable def criticalTrialE {D : ℕ} (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := Matrix.of fun x y =>
  ∑ b : Bool, A b x.1 y.1 * star (A b x.2 y.2)

/-- B_A, with horizontal bit and both open auxiliary indices. -/
noncomputable def criticalTrialB {D : ℕ} (q : ℝ) (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Bool × (Fin D × Fin D)) (Bool × (Fin D × Fin D)) ℂ :=
  Matrix.of fun x y => ∑ s : Bool,
    ((criticalLocalColumn q s x.1 * criticalLocalColumn q s y.1 : ℝ) : ℂ) *
      criticalTrialPencil q s A x.2.1 y.2.1 * star (criticalTrialPencil q s A x.2.2 y.2.2)

/-- The j-row column C_j with each horizontal index retained. The
bottom A has no star; the top open A is entrywise conjugated. In the
physical product the even columns will use the full matrix adjoint. -/
noncomputable def criticalTrialColumn {D : ℕ} (q : ℝ)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (j : ℕ) :
    Matrix (Bits j × (Fin D × Fin D)) (Bits j × (Fin D × Fin D)) ℂ :=
  Matrix.of fun x y =>
    ∑ b : Bits (j+1),
      (↑(∏ i : Fin j, criticalLocalSlice q (b i.succ) (b i.castSucc) (x.1 i) (y.1 i)) : ℂ) *
        A (b 0) x.2.1 y.2.1 * star (A (b (Fin.last j)) x.2.2 y.2.2)

theorem criticalTrialColumn_zero {D : ℕ} (q : ℝ)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (x y : Bits 0 × (Fin D × Fin D)) :
    criticalTrialColumn q A 0 x y = criticalTrialE A x.2 y.2 := by
  simp only [criticalTrialColumn,criticalTrialE,Matrix.of_apply,Fin.prod_univ_zero,
    Complex.ofReal_one,one_mul,show (Fin.last 0)=(0 : Fin 1) from rfl]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun _ => rfl)

private theorem criticalTrialColumn_one_expanded {D : ℕ} (q : ℝ)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (x y : Bits 1 × (Fin D × Fin D)) :
    criticalTrialColumn q A 1 x y =
      ∑ b₀ : Bool, ∑ b₁ : Bool,
        (criticalLocalSlice q b₁ b₀ (x.1 0) (y.1 0) : ℂ) *
          A b₀ x.2.1 y.2.1 * star (A b₁ x.2.2 y.2.2) := by
  unfold criticalTrialColumn
  simp only [Matrix.of_apply,Fin.prod_univ_one]
  let f (b : Bool × Bool) : ℂ :=
    (criticalLocalSlice q b.2 b.1 (x.1 0) (y.1 0) : ℂ) *
      A b.1 x.2.1 y.2.1 * star (A b.2 x.2.2 y.2.2)
  change _ = ∑ b₀ : Bool, ∑ b₁ : Bool, f (b₀,b₁)
  rw [← Fintype.sum_prod_type f]
  exact Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _ (fun _ => rfl)

theorem criticalTrialColumn_one {D : ℕ} (q : ℝ)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (x y : Bits 1 × (Fin D × Fin D)) :
    criticalTrialColumn q A 1 x y = criticalTrialB q A (x.1 0,x.2) (y.1 0,y.2) := by
  rw [criticalTrialColumn_one_expanded]
  simp only [criticalTrialB,criticalTrialPencil,criticalLocalSlice,Matrix.of_apply,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,Complex.ofReal_sum,
    Complex.ofReal_mul,star_sum,StarMul.star_mul,Complex.star_def,Complex.conj_ofReal,
    Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    enter [2,b₀]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs =>
    enter [2,s]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro b₀ _
  apply Finset.sum_congr rfl
  intro b₁ _
  ring

end CornerActualScan
end IsingInAField
