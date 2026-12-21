import IsingInAField.CriticalModeProduct
import Mathlib.Algebra.GeomSum

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The periodic angles for odd parity, and the midpoint angles for even parity. -/
noncomputable def criticalMomentumAngle {L : ℕ} (antiperiodic : Bool) (j : Fin L) : ℝ :=
  2 * Real.pi * ((j.val : ℝ) + if antiperiodic then 1/2 else 0) / (L : ℝ)

def criticalMomentumParity (antiperiodic : Bool) : ℂ := if antiperiodic then 1 else -1

noncomputable def criticalMomentumRoot {L : ℕ} (antiperiodic : Bool) (j : Fin L) : ℂ :=
  Complex.exp ((criticalMomentumAngle antiperiodic j : ℂ) * Complex.I)

theorem criticalMomentumRoot_ne_zero {L : ℕ} (antiperiodic : Bool) (j : Fin L) :
    criticalMomentumRoot antiperiodic j ≠ 0 := Complex.exp_ne_zero _

theorem criticalMomentumAngle_mem_Ico {L : ℕ} (antiperiodic : Bool) (j : Fin L) :
    criticalMomentumAngle antiperiodic j ∈ Set.Ico (0 : ℝ) (2*Real.pi) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j.val : ℝ)+1 ≤ (L : ℝ) := by exact_mod_cast j.isLt
  have hp : 0 < 2*Real.pi := by positivity
  unfold criticalMomentumAngle
  refine ⟨div_nonneg (mul_nonneg hp.le ?_) hL.le, (div_lt_iff₀ hL).2 ?_⟩
  · cases antiperiodic
    · simp
    · simp; positivity
  · apply mul_lt_mul_of_pos_left _ hp
    cases antiperiodic
    · simp
    · simp; linarith

theorem criticalMomentumRoot_pow {L : ℕ} (antiperiodic : Bool) (j : Fin L) :
    criticalMomentumRoot antiperiodic j ^ L = -criticalMomentumParity antiperiodic := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  unfold criticalMomentumRoot
  rw [← Complex.exp_nat_mul]
  have h : (L : ℂ) * ((criticalMomentumAngle antiperiodic j : ℂ) * Complex.I) =
      (j.val : ℂ) * (2 * Real.pi * Complex.I) +
        (if antiperiodic then Real.pi * Complex.I else 0) := by
    cases antiperiodic <;>
      simp only [criticalMomentumAngle,Bool.false_eq_true,if_false,if_true,Complex.ofReal_div,
        Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,Complex.ofReal_add,
        Complex.ofReal_zero] <;> field_simp <;> ring
  rw [h,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,one_mul]
  cases antiperiodic <;> simp [criticalMomentumParity,Complex.exp_pi_mul_I]

theorem criticalMomentumRoot_conj {L : ℕ} (antiperiodic : Bool) (j : Fin L) :
    star (criticalMomentumRoot antiperiodic j) = (criticalMomentumRoot antiperiodic j)⁻¹ := by
  unfold criticalMomentumRoot
  rw [← Complex.exp_neg]
  simp [Complex.star_def,← Complex.exp_conj]

private theorem criticalMomentumAngle_injective {L : ℕ} (antiperiodic : Bool) :
    Function.Injective (criticalMomentumAngle (L := L) antiperiodic) := by
  intro j k h
  have hp : 2*Real.pi ≠ 0 := by positivity
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  unfold criticalMomentumAngle at h
  have h' := mul_left_cancel₀ hp ((div_left_inj' hL).mp h)
  apply Fin.ext
  exact_mod_cast (add_right_cancel h' : (j.val : ℝ) = (k.val : ℝ))

theorem criticalMomentumRoot_injective {L : ℕ} (antiperiodic : Bool) :
    Function.Injective (criticalMomentumRoot (L := L) antiperiodic) := by
  intro j k h
  unfold criticalMomentumRoot at h
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hangle : criticalMomentumAngle antiperiodic j =
      criticalMomentumAngle antiperiodic k + (m : ℝ) * (2*Real.pi) := by
    have hr := congrArg Complex.im hm
    simpa [Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im] using hr
  have hj := criticalMomentumAngle_mem_Ico antiperiodic j
  have hk := criticalMomentumAngle_mem_Ico antiperiodic k
  have hp : 0 < 2*Real.pi := by positivity
  have hm₀ : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith only [hangle,hj.1,hk.2,mul_nonneg (sub_nonneg.mpr hle) hp.le]
    · have hle : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith only [hangle,hj.2,hk.1,mul_nonneg (sub_nonneg.mpr hle) hp.le]
  subst m
  exact criticalMomentumAngle_injective antiperiodic (by simpa using hangle)

/-- Unnormalized Fourier change of basis, with coefficient zⱼⁱ at row i. -/
noncomputable def criticalMomentumMatrix (L : ℕ) (antiperiodic : Bool) :
    Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j => criticalMomentumRoot antiperiodic j ^ i.val

/-- The finite periodic or antiperiodic momentum modes are orthogonal and
have squared norm L. -/
theorem criticalMomentumMatrix_conjTranspose_mul (L : ℕ) (antiperiodic : Bool) :
    (criticalMomentumMatrix L antiperiodic).conjTranspose * criticalMomentumMatrix L antiperiodic =
      (L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  ext j k
  simp only [criticalMomentumMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    star_pow,criticalMomentumRoot_conj,← mul_pow,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases h : j = k
  · subst k
    simp [criticalMomentumRoot_ne_zero]
  · rw [if_neg h,mul_zero]
    let z := (criticalMomentumRoot antiperiodic j)⁻¹ * criticalMomentumRoot antiperiodic k
    change ∑ i : Fin L, z ^ i.val = 0
    have hne : z ≠ 1 := by
      intro he
      have hz := criticalMomentumRoot_ne_zero antiperiodic j
      have : criticalMomentumRoot antiperiodic k = criticalMomentumRoot antiperiodic j := by
        have hh := congrArg (criticalMomentumRoot antiperiodic j * ·) he
        simpa only [z,← mul_assoc,mul_inv_cancel₀ hz,one_mul,mul_one] using hh
      exact h ((criticalMomentumRoot_injective antiperiodic this).symm)
    have hp : z^L = 1 := by
      simp only [z,mul_pow,inv_pow,criticalMomentumRoot_pow]
      cases antiperiodic <;> simp [criticalMomentumParity]
    rw [Fin.sum_univ_eq_sum_range (fun i => z^i),geom_sum_eq hne,hp,sub_self,zero_div]

theorem criticalMomentumRoot_mulVec (n : ℕ) (antiperiodic : Bool) (j : Fin (n+2)) :
    let z := criticalMomentumRoot antiperiodic j
    let η := criticalMomentumParity antiperiodic
    (criticalMajoranaShift n η).mulVec (fun i => z ^ i.val) =
      z⁻¹ • (fun i => z ^ i.val) := by
  exact criticalMajoranaShift_momentum n _ _ (criticalMomentumRoot_ne_zero _ j)
    (by cases antiperiodic <;> simp [criticalMomentumParity]) (criticalMomentumRoot_pow _ j)

end CornerActualScan
end IsingInAField
