import IsingInAField.CriticalPhaseCross
import Mathlib.Data.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

open Matrix
open scoped ComplexOrder

namespace IsingInAField
namespace CornerActualScan

theorem criticalAntiperiodicMultiplier_re_pos {L : ℕ} (j : Fin L) :
    0 < (criticalGridMultiplier true j).re := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hθ : 0 < criticalMomentumAngle true j := by
    simp only [criticalMomentumAngle,if_true]
    positivity
  have hu := (criticalMomentumAngle_mem_Ico true j).2
  have hs : 0 < Real.sin (criticalMomentumAngle true j/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  unfold criticalGridMultiplier criticalModeMultiplier
  rw [if_neg hθ.ne',div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,sub_zero,add_zero]
  exact mul_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) hs) (by positivity)

/-- The symmetric part of the physical antiperiodic phase matrix is
strictly positive. This avoids singular modes of principal cuts. -/
theorem criticalPhaseHermitianPart_posDef (L : ℕ) (hL : 0 < L) :
    let O := Complex.ofRealHom.mapMatrix (criticalPhaseMatrix L true)
    (O + O.conjTranspose).PosDef := by
  dsimp only
  let F := criticalMomentumMatrix L true
  let B := F.conjTranspose
  let b : ℂ := (L : ℂ)⁻¹
  let u := criticalGridMultiplier (L := L) true
  let D := diagonal (fun j => ((2*(u j).re/(L : ℝ) : ℝ) : ℂ))
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hBF : ((b • B) * F) = 1 := by
    rw [Matrix.smul_mul,show B*F = (L : ℂ) • 1 from criticalMomentumMatrix_conjTranspose_mul _ _,
      smul_smul,show b*(L : ℂ) = 1 from inv_mul_cancel₀ hL',one_smul]
  have hFB := Matrix.mul_eq_one_comm.mp hBF
  have hB : Function.Injective B.mulVec := by
    intro x y h
    have h' := congrArg ((b • F).mulVec) h
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.smul_mul,← Matrix.mul_smul,hFB,
      Matrix.one_mulVec,Matrix.one_mulVec] at h'
    exact h'
  have hdiag : D.PosDef := by
    apply Matrix.PosDef.diagonal
    intro j
    exact Complex.zero_lt_real.mpr (show 0 < 2*(u j).re/(L : ℝ)
      from div_pos (mul_pos (by norm_num) (criticalAntiperiodicMultiplier_re_pos j))
        (by exact_mod_cast hL))
  have hb : star b = b := by simp [b,Complex.star_def]
  have hEq : F * diagonal u * (b • B) + (F * diagonal u * (b • B)).conjTranspose =
      B.conjTranspose * D * B := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,hb,
      show B.conjTranspose = F from Matrix.conjTranspose_conjTranspose _,
      Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
    rw [← smul_add,← Matrix.mul_add,← Matrix.add_mul,← Matrix.mul_smul]
    congr 2
    ext i j
    simp [D,b,Matrix.smul_apply]
    change (L : ℂ)⁻¹ * ((u i + star (u i)) * B i j) =
      2 * ((u i).re : ℂ) / (L : ℂ) * B i j
    rw [Complex.star_def,Complex.add_conj]
    push_cast
    ring
  rw [criticalPhaseMatrix_cast]
  change F * diagonal u * (b • B) + (F * diagonal u * (b • B)).conjTranspose |>.PosDef
  rw [hEq]
  exact hdiag.conjTranspose_mul_mul_same hB

end CornerActualScan
end IsingInAField
