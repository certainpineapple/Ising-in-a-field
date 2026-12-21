import IsingInAField.CriticalRotatedMajorana

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

theorem criticalRotatedMajorana_sq {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1)
    (p : Fin L × Bool) :
    criticalRotatedMajorana U V p * criticalRotatedMajorana U V p = 1 := by
  have h := criticalRotatedMajorana_anticommutator U V hU hV p p
  rw [if_pos rfl] at h
  let A := criticalRotatedMajorana U V p * criticalRotatedMajorana U V p
  have hh : (2 : ℂ) • A = (2 : ℂ) • (1 : Matrix (Bits L) (Bits L) ℂ) := by
    simpa only [two_smul,two_nsmul,A] using h
  have hc := congrArg ((2 : ℂ)⁻¹ • ·) hh
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul,A] using hc

theorem criticalRotatedMajorana_swap {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1)
    (p q : Fin L × Bool) (hpq : p ≠ q) :
    criticalRotatedMajorana U V p * criticalRotatedMajorana U V q =
      -(criticalRotatedMajorana U V q * criticalRotatedMajorana U V p) := by
  have h := criticalRotatedMajorana_anticommutator U V hU hV p q
  rw [if_neg hpq] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The commuting sign -i a'_j b'_j in the real orthogonal rotated basis. -/
noncomputable def criticalRotatedSign {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (j : Fin L) : Matrix (Bits L) (Bits L) ℂ :=
  -Complex.I • (criticalRotatedMajorana U V (j,false) * criticalRotatedMajorana U V (j,true))

theorem criticalRotatedSign_sq {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (j : Fin L) :
    criticalRotatedSign U V j * criticalRotatedSign U V j = 1 := by
  let A := criticalRotatedMajorana U V (j,false)
  let B := criticalRotatedMajorana U V (j,true)
  have hAB : B*A = -(A*B) := criticalRotatedMajorana_swap U V hU hV _ _ (by simp)
  have ha : A*A = 1 := criticalRotatedMajorana_sq U V hU hV _
  have hb : B*B = 1 := criticalRotatedMajorana_sq U V hU hV _
  have hprod : (A*B)*(A*B) = -1 := by
    calc
      _ = A*(B*A)*B := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hAB,Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc A A B,ha,one_mul,hb]
  change (-Complex.I • (A*B)) * (-Complex.I • (A*B)) = 1
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hprod,neg_mul_neg,Complex.I_mul_I,neg_smul,
    one_smul,neg_neg]

theorem criticalRotatedSign_isHermitian (n : ℕ)
    (U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1)
    (j : Fin (n+1)) : (criticalRotatedSign U V j).IsHermitian := by
  change (criticalRotatedSign U V j).conjTranspose = _
  unfold criticalRotatedSign
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    criticalRotatedMajorana_isHermitian n U V (j,true),
    criticalRotatedMajorana_isHermitian n U V (j,false),
    criticalRotatedMajorana_swap U V hU hV (j,true) (j,false) (by simp),
    star_neg,Complex.star_def,Complex.conj_I,neg_neg,smul_neg,neg_smul]

theorem criticalRotatedSign_commutes_majorana {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1)
    (i j : Fin L) (b : Bool) (hij : i ≠ j) :
    Commute (criticalRotatedMajorana U V (i,b)) (criticalRotatedSign U V j) := by
  apply Commute.smul_right
  let C := criticalRotatedMajorana U V (i,b)
  let A := criticalRotatedMajorana U V (j,false)
  let B := criticalRotatedMajorana U V (j,true)
  have hcA : C*A = -(A*C) := criticalRotatedMajorana_swap U V hU hV _ _ (by simp [hij])
  have hcB : C*B = -(B*C) := criticalRotatedMajorana_swap U V hU hV _ _ (by simp [hij])
  change C*(A*B) = (A*B)*C
  rw [← Matrix.mul_assoc,hcA,Matrix.neg_mul,Matrix.mul_assoc,hcB,Matrix.mul_neg,neg_neg,
    ← Matrix.mul_assoc]

theorem criticalRotatedSign_pairwise {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1)
    (i j : Fin L) (hij : i ≠ j) :
    Commute (criticalRotatedSign U V i) (criticalRotatedSign U V j) := by
  exact ((criticalRotatedSign_commutes_majorana U V hU hV i j false hij).symm.mul_right
    (criticalRotatedSign_commutes_majorana U V hU hV i j true hij).symm).smul_right (-Complex.I) |>.symm

theorem criticalRotatedSign_anticommutes_own_a {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (i : Fin L) :
    criticalRotatedMajorana U V (i,false) * criticalRotatedSign U V i =
      -(criticalRotatedSign U V i * criticalRotatedMajorana U V (i,false)) := by
  let A := criticalRotatedMajorana U V (i,false)
  let B := criticalRotatedMajorana U V (i,true)
  have hAB : B*A = -(A*B) := criticalRotatedMajorana_swap U V hU hV _ _ (by simp)
  change A * (-Complex.I • (A*B)) = -((-Complex.I • (A*B))*A)
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc A B A,hAB,
    Matrix.mul_neg,smul_neg,neg_neg]

end CornerActualScan
end IsingInAField
