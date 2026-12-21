import IsingInAField.CriticalMajoranaMode
import IsingInAField.CriticalMomentumMultipliers

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem matrix_transpose_mulVec_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.transpose*M = 1) (v : ι → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hv : M.mulVec v = z • v) :
    M.transpose.mulVec v = z⁻¹ • v := by
  have h := congrArg (M.transpose.mulVec) hv
  rw [Matrix.mulVec_mulVec,hM,Matrix.one_mulVec,Matrix.mulVec_smul] at h
  simpa only [smul_smul,inv_mul_cancel₀ hz,one_smul] using (congrArg (z⁻¹ • ·) h).symm

private theorem criticalMomentumOperator_mulVec {L : ℕ} (hL : 0 < L)
    (anti : Bool) (d : Fin L → ℂ) (j : Fin L) :
    let v := fun i : Fin L => criticalMomentumRoot anti j ^ i.val
    (criticalMomentumOperator anti d).mulVec v = (d j) • v := by
  dsimp only
  funext i
  have h := congrFun (congrFun (criticalMomentumOperator_mul_basis hL anti d) i) j
  rw [Matrix.mul_diagonal] at h
  simpa only [Matrix.mul_apply,criticalMomentumMatrix,Matrix.of_apply,
    Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm (d j)] using h

/-- The GO quadratic coefficient matrix is diagonal in the actual finite
mode basis, with the phases from the paper's symbol. -/
theorem criticalDispersionPhase_mulVec {L : ℕ} (hL : 0 < L) (anti : Bool) (j : Fin L) :
    let M := Complex.ofRealHom.mapMatrix (criticalDispersionMatrix L anti * criticalPhaseMatrix L anti)
    let v := fun i : Fin L => criticalMomentumRoot anti j ^ i.val
    let γ := (criticalModeDispersion (criticalMomentumAngle anti j) : ℂ)
    let u := criticalGridMultiplier anti j
    M.mulVec v = (γ*u) • v ∧ M.transpose.mulVec v = (γ*star u) • v := by
  dsimp only
  let G := Complex.ofRealHom.mapMatrix (criticalDispersionMatrix L anti)
  let O := Complex.ofRealHom.mapMatrix (criticalPhaseMatrix L anti)
  let v : Fin L → ℂ := fun i => criticalMomentumRoot anti j ^ i.val
  let γ := (criticalModeDispersion (criticalMomentumAngle anti j) : ℂ)
  let u := criticalGridMultiplier anti j
  have hG : G.mulVec v = γ • v := by
    unfold G
    rw [criticalDispersionMatrix_cast]
    exact criticalMomentumOperator_mulVec hL anti _ j
  have hO : O.mulVec v = u • v := by
    unfold O
    rw [criticalPhaseMatrix_cast]
    exact criticalMomentumOperator_mulVec hL anti _ j
  have hu : u * star u = 1 := by
    rw [Complex.star_def,Complex.mul_conj,show Complex.normSq u = 1 from
      criticalGridMultiplier_normSq anti j,Complex.ofReal_one]
  have hune : u ≠ 0 := by
    intro h
    rw [h,zero_mul] at hu
    exact zero_ne_one hu
  have hut : u⁻¹ = star u := inv_eq_of_mul_eq_one_right hu
  have hOt : O.transpose*O = 1 := by
    have h := congrArg (Complex.ofRealHom.mapMatrix :
      Matrix (Fin L) (Fin L) ℝ →+* Matrix (Fin L) (Fin L) ℂ)
      (criticalPhaseMatrix_orthogonal L hL anti)
    simpa only [map_mul,map_one,O] using h
  have hGt : G.transpose = G := congrArg (Complex.ofRealHom.mapMatrix :
      Matrix (Fin L) (Fin L) ℝ →+* Matrix (Fin L) (Fin L) ℂ)
      (criticalDispersionMatrix_isSymm L anti)
  rw [map_mul]
  change (G*O).mulVec v = (γ*u) • v ∧ (G*O).transpose.mulVec v = (γ*star u) • v
  constructor
  · rw [← Matrix.mulVec_mulVec,hO,Matrix.mulVec_smul,hG,smul_smul,mul_comm u γ]
  · rw [Matrix.transpose_mul,hGt,← Matrix.mulVec_mulVec,hG,Matrix.mulVec_smul,
      matrix_transpose_mulVec_of_orthogonal O hOt v u hune hO,hut,smul_smul]

theorem criticalNegativeShift_mulVec (n : ℕ) (anti : Bool) (j : Fin (n+2)) :
    let S := -criticalMajoranaShift n (criticalMomentumParity anti)
    let z := criticalMomentumRoot anti j
    let v := fun i : Fin (n+2) => z ^ i.val
    S.mulVec v = (-z⁻¹) • v ∧ S.transpose.mulVec v = (-z) • v := by
  dsimp only
  let S := criticalMajoranaShift n (criticalMomentumParity anti)
  let z := criticalMomentumRoot anti j
  let v : Fin (n+2) → ℂ := fun i => z ^ i.val
  have hz : z ≠ 0 := criticalMomentumRoot_ne_zero anti j
  have hη : criticalMomentumParity anti ^ 2 = 1 := by cases anti <;> simp [criticalMomentumParity]
  have hS : S.mulVec v = z⁻¹ • v := criticalMomentumRoot_mulVec n anti j
  have hSt : S.transpose.mulVec v = z • v := by
    simpa only [inv_inv] using matrix_transpose_mulVec_of_orthogonal S
      (criticalMajoranaShift_transpose_mul n _ hη) v (z⁻¹) (inv_ne_zero hz) hS
  change (-S).mulVec v = (-z⁻¹) • v ∧ (-S).transpose.mulVec v = (-z) • v
  simp only [Matrix.transpose_neg,Matrix.neg_mulVec,hS,hSt,neg_smul,and_self]

end CornerActualScan
end IsingInAField
