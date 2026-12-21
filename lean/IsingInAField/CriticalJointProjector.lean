import IsingInAField.CriticalRotatedSign
import Mathlib.Data.Finset.NoncommProd

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The spectral projector for one prescribed sign. -/
noncomputable def criticalJointFactor {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (s : Bits L) (j : Fin L) : Matrix (Bits L) (Bits L) ℂ :=
  (2 : ℂ)⁻¹ • (1 + (chainSpin (s j) : ℂ) • criticalRotatedSign U V j)

private theorem critical_chainSpin_sq (b : Bool) : (chainSpin b : ℂ)*(chainSpin b : ℂ) = 1 := by
  cases b <;> simp [chainSpin]

private theorem criticalJointFactor_commute {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L) (i j : Fin L) (hij : i ≠ j) :
    Commute (criticalJointFactor U V s i) (criticalJointFactor U V s j) := by
  let X := (chainSpin (s i) : ℂ) • criticalRotatedSign U V i
  let Y := (chainSpin (s j) : ℂ) • criticalRotatedSign U V j
  have h : Commute X Y :=
    ((criticalRotatedSign_pairwise U V hU hV i j hij).smul_left _).smul_right _
  change Commute ((2:ℂ)⁻¹ • (1+X)) ((2:ℂ)⁻¹ • (1+Y))
  exact (((Commute.one_left (1+Y)).add_left ((Commute.one_right X).add_right h)).smul_left _).smul_right _

private theorem criticalJointFactor_idempotent {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L) (i : Fin L) :
    criticalJointFactor U V s i * criticalJointFactor U V s i = criticalJointFactor U V s i := by
  let X := (chainSpin (s i) : ℂ) • criticalRotatedSign U V i
  have hX : X*X = 1 := by
    unfold X
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,criticalRotatedSign_sq U V hU hV,
      critical_chainSpin_sq,one_smul]
  have he : (1+X)*(1+X) = (2 : ℂ) • (1+X) := by
    simp only [Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,hX,two_smul]
    abel
  unfold criticalJointFactor
  change ((2:ℂ)⁻¹ • (1+X)) * ((2:ℂ)⁻¹ • (1+X)) = _
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,smul_smul]
  congr 1
  norm_num

private theorem criticalJointFactor_sign_action {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L) (i : Fin L) :
    criticalRotatedSign U V i * criticalJointFactor U V s i =
      (chainSpin (s i) : ℂ) • criticalJointFactor U V s i := by
  let S := criticalRotatedSign U V i
  let ε := (chainSpin (s i) : ℂ)
  have h : S * (1+ε • S) = ε • (1+ε • S) := by
    rw [Matrix.mul_add,mul_one,Matrix.mul_smul,show S*S = 1 from criticalRotatedSign_sq U V hU hV i,
      smul_add,smul_smul,show ε*ε = 1 from critical_chainSpin_sq (s i),one_smul,add_comm]
  change S * ((2:ℂ)⁻¹ • (1+ε • S)) = ε • ((2:ℂ)⁻¹ • (1+ε • S))
  rw [Matrix.mul_smul,h,smul_comm]

private theorem criticalJointFactor_hermitian (n : ℕ) (U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits (n+1)) (i : Fin (n+1)) :
    (criticalJointFactor U V s i).IsHermitian := by
  change (criticalJointFactor U V s i).conjTranspose = _
  unfold criticalJointFactor
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,criticalRotatedSign_isHermitian n U V hU hV i]
  simp [Complex.star_def]

/-- Ordered product of the commuting projectors on a selected group of sites. -/
noncomputable def criticalJointPartialProjector {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L) (J : Finset (Fin L)) :
    Matrix (Bits L) (Bits L) ℂ :=
  J.noncommProd (criticalJointFactor U V s)
    (fun i _ j _ hij => criticalJointFactor_commute U V hU hV s i j hij)

/-- The joint projector for a full assignment of the mode signs. -/
noncomputable def criticalJointProjector {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L) :
    Matrix (Bits L) (Bits L) ℂ := criticalJointPartialProjector U V hU hV s Finset.univ

private theorem criticalJointPartial_insert {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L)
    (J : Finset (Fin L)) (i : Fin L) (hi : i ∉ J) :
    criticalJointPartialProjector U V hU hV s (insert i J) =
      criticalJointFactor U V s i * criticalJointPartialProjector U V hU hV s J :=
  Finset.noncommProd_insert_of_not_mem _ _ _ _ hi

private theorem criticalJointPartial_factor_commutes {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L)
    (J : Finset (Fin L)) (i : Fin L) (hi : i ∉ J) :
    Commute (criticalJointFactor U V s i) (criticalJointPartialProjector U V hU hV s J) := by
  apply Finset.noncommProd_commute
  intro j hj
  exact criticalJointFactor_commute U V hU hV s i j (fun h => hi (h.symm ▸ hj))

theorem criticalJointPartial_idempotent {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L) (J : Finset (Fin L)) :
    let P := criticalJointPartialProjector U V hU hV s J
    P*P = P := by
  induction J using Finset.induction_on with
  | empty => simp [criticalJointPartialProjector]
  | insert i J hi ih =>
    dsimp only at ih ⊢
    rw [criticalJointPartial_insert U V hU hV s J i hi,
      (criticalJointPartial_factor_commutes U V hU hV s J i hi).symm.mul_mul_mul_comm,
      criticalJointFactor_idempotent U V hU hV,ih]

theorem criticalJointPartial_isHermitian (n : ℕ) (U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits (n+1)) (J : Finset (Fin (n+1))) :
    (criticalJointPartialProjector U V hU hV s J).IsHermitian := by
  induction J using Finset.induction_on with
  | empty => simp [criticalJointPartialProjector,Matrix.IsHermitian]
  | insert i J hi ih =>
    change (criticalJointPartialProjector U V hU hV s _).conjTranspose = _
    rw [criticalJointPartial_insert U V hU hV s J i hi,Matrix.conjTranspose_mul,ih,
      criticalJointFactor_hermitian n U V hU hV]
    exact (criticalJointPartial_factor_commutes U V hU hV s J i hi).eq.symm

theorem criticalJointProjector_sign_action {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L) (i : Fin L) :
    criticalRotatedSign U V i * criticalJointProjector U V hU hV s =
      (chainSpin (s i) : ℂ) • criticalJointProjector U V hU hV s := by
  unfold criticalJointProjector
  rw [← Finset.insert_erase (Finset.mem_univ i),
    criticalJointPartial_insert U V hU hV s _ i (Finset.not_mem_erase _ _),
    ← Matrix.mul_assoc,criticalJointFactor_sign_action U V hU hV,Matrix.smul_mul]

private theorem criticalJointPartial_sign_trace_zero {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1)
    (s : Bits L) (J : Finset (Fin L)) (i : Fin L) (hi : i ∉ J) :
    trace (criticalRotatedSign U V i * criticalJointPartialProjector U V hU hV s J) = 0 := by
  let A := criticalRotatedMajorana U V (i,false)
  let P := criticalJointPartialProjector U V hU hV s J
  let S := criticalRotatedSign U V i
  have hP : Commute A P := by
    apply Finset.noncommProd_commute
    intro j hj
    unfold criticalJointFactor
    have hs : Commute A (criticalRotatedSign U V j) :=
      criticalRotatedSign_commutes_majorana U V hU hV i j false (fun h => hi (h.symm ▸ hj))
    exact ((Commute.one_right A).add_right (hs.smul_right _)).smul_right _
  have hS : A*S = -(S*A) := criticalRotatedSign_anticommutes_own_a U V hU hV i
  have hA : A*A = 1 := criticalRotatedMajorana_sq U V hU hV _
  have hw : A*(S*P)*A = -(S*P) := by
    calc
      _ = (A*S)*P*A := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hS,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_assoc S A P,hP.eq,
          Matrix.mul_assoc S (P*A) A,Matrix.mul_assoc P A A,hA,mul_one]
  have ht := congrArg trace hw
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hA,one_mul,Matrix.trace_neg] at ht
  change trace (S*P) = 0
  linear_combination (1/2 : ℂ) * ht

theorem criticalJointPartial_trace {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L) (J : Finset (Fin L)) :
    trace (criticalJointPartialProjector U V hU hV s J) = (2 : ℂ)^L * ((2 : ℂ)⁻¹)^J.card := by
  induction J using Finset.induction_on with
  | empty => simp [criticalJointPartialProjector,Matrix.trace_one,Fintype.card_fun]
  | insert i J hi ih =>
    rw [criticalJointPartial_insert U V hU hV s J i hi]
    unfold criticalJointFactor
    rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.add_mul,one_mul,Matrix.smul_mul,Matrix.trace_add,
      Matrix.trace_smul,criticalJointPartial_sign_trace_zero U V hU hV s J i hi,smul_zero,
      add_zero,ih,Finset.card_insert_of_not_mem hi,pow_succ]
    simp only [smul_eq_mul]
    ring

/-- All joint sign projectors have trace one irrespective of how the
orthogonal one-particle bases were chosen. -/
theorem criticalJointProjector_trace {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (s : Bits L) :
    trace (criticalJointProjector U V hU hV s) = 1 := by
  rw [criticalJointProjector,criticalJointPartial_trace,Finset.card_univ,Fintype.card_fin,
    ← mul_pow,mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_pow]

end CornerActualScan
end IsingInAField
