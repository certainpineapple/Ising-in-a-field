import IsingInAField.CriticalMomentumGrid
import Mathlib.Data.Fin.Rev

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Conjugate momentum index on either uniform grid. The periodic zero
angle is fixed, and the antiperiodic reflection is Fin.rev. -/
def criticalMomentumReflection {L : ℕ} (antiperiodic : Bool) (j : Fin L) : Fin L :=
  if antiperiodic then j.rev else if h : j.val = 0 then j
    else ⟨L-j.val, Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) (Nat.pos_of_ne_zero h)⟩

private theorem criticalMomentumAngle_reflection_calc {L : ℕ} (antiperiodic : Bool)
    (j : Fin L) :
    criticalMomentumAngle antiperiodic (criticalMomentumReflection antiperiodic j) =
      if criticalMomentumAngle antiperiodic j = 0 then 0
        else 2*Real.pi - criticalMomentumAngle antiperiodic j := by
  have hp : 0 < 2*Real.pi := by positivity
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  cases antiperiodic
  · by_cases hj : j.val = 0
    · simp [criticalMomentumReflection,criticalMomentumAngle,hj]
    · have hj' : 0 < (j.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
      have hn : 2*Real.pi*(j.val : ℝ)/(L : ℝ) ≠ 0 := (div_pos (mul_pos hp hj') hL).ne'
      simp only [criticalMomentumReflection,criticalMomentumAngle,Bool.false_eq_true,if_false,
        dif_neg hj,add_zero,Fin.val_mk,if_neg hn]
      rw [Nat.cast_sub j.isLt.le]
      field_simp
      ring
  · have hn : 2*Real.pi*((j.val : ℝ)+1/2)/(L : ℝ) ≠ 0 := by positivity
    simp only [criticalMomentumReflection,criticalMomentumAngle,if_true,Fin.val_rev,if_neg hn]
    rw [Nat.cast_sub (by omega : j.val+1 ≤ L),Nat.cast_add,Nat.cast_one]
    field_simp
    ring

theorem criticalMomentumRoot_reflection {L : ℕ} (antiperiodic : Bool) (j : Fin L) :
    criticalMomentumRoot antiperiodic (criticalMomentumReflection antiperiodic j) =
      star (criticalMomentumRoot antiperiodic j) := by
  rw [criticalMomentumRoot_conj]
  unfold criticalMomentumRoot
  rw [criticalMomentumAngle_reflection_calc]
  by_cases h : criticalMomentumAngle antiperiodic j = 0
  · simp [h]
  · rw [if_neg h,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
    simp [Complex.exp_two_pi_mul_I]

theorem criticalMomentumReflection_involutive {L : ℕ} (antiperiodic : Bool) :
    Function.Involutive (criticalMomentumReflection (L := L) antiperiodic) := by
  intro j
  apply criticalMomentumRoot_injective antiperiodic
  rw [criticalMomentumRoot_reflection,criticalMomentumRoot_reflection,star_star]

def criticalMomentumReflectionEquiv (L : ℕ) (antiperiodic : Bool) : Equiv.Perm (Fin L) :=
  (criticalMomentumReflection_involutive antiperiodic).toPerm _

/-- The critical mode multiplier with the isolated periodic zero mode set to
one, as in the paper. At that mode the dispersion vanishes. -/
noncomputable def criticalGridMultiplier {L : ℕ} (antiperiodic : Bool) (j : Fin L) : ℂ :=
  if criticalMomentumAngle antiperiodic j = 0 then 1
    else criticalModeMultiplier (criticalMomentumAngle antiperiodic j)

theorem criticalGridMultiplier_reflection {L : ℕ} (antiperiodic : Bool) (j : Fin L) :
    criticalGridMultiplier antiperiodic (criticalMomentumReflection antiperiodic j) =
      star (criticalGridMultiplier antiperiodic j) := by
  have hj := (criticalMomentumAngle_mem_Ico antiperiodic j).2
  unfold criticalGridMultiplier
  rw [criticalMomentumAngle_reflection_calc]
  by_cases h : criticalMomentumAngle antiperiodic j = 0
  · simp [h]
  · simp only [if_neg h,if_neg (sub_ne_zero.mpr (ne_of_gt hj))]
    exact criticalModeMultiplier_reflect _

theorem criticalGridMultiplier_normSq {L : ℕ} (antiperiodic : Bool) (j : Fin L) :
    Complex.normSq (criticalGridMultiplier antiperiodic j) = 1 := by
  unfold criticalGridMultiplier
  split_ifs <;> simp [criticalModeMultiplier_normSq]

theorem criticalGridDispersion_reflection {L : ℕ} (antiperiodic : Bool) (j : Fin L) :
    criticalModeDispersion (criticalMomentumAngle antiperiodic (criticalMomentumReflection antiperiodic j)) =
      criticalModeDispersion (criticalMomentumAngle antiperiodic j) := by
  rw [criticalMomentumAngle_reflection_calc]
  by_cases h : criticalMomentumAngle antiperiodic j = 0
  · simp [h]
  · simp only [if_neg h,criticalModeDispersion_reflect]

theorem criticalGridMultiplier_fixed {L : ℕ} (antiperiodic : Bool) (j : Fin L)
    (hj : criticalMomentumReflection antiperiodic j = j) :
    criticalGridMultiplier antiperiodic j = 1 := by
  unfold criticalGridMultiplier
  by_cases h : criticalMomentumAngle antiperiodic j = 0
  · exact if_pos h
  · rw [if_neg h]
    have he := criticalMomentumAngle_reflection_calc antiperiodic j
    rw [hj,if_neg h] at he
    rw [show criticalMomentumAngle antiperiodic j = Real.pi by linarith,
      criticalModeMultiplier_pi]

/-- The phase factors from the conjugate momentum pairs, including all
self-conjugate modes, have product one. -/
theorem criticalGridMultiplier_prod (L : ℕ) (antiperiodic : Bool) :
    (∏ j : Fin L, criticalGridMultiplier antiperiodic j) = 1 := by
  apply Finset.prod_involution (fun j _ => criticalMomentumReflection antiperiodic j)
  · intro j _
    rw [criticalGridMultiplier_reflection]
    simpa [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.star_def] using
      (Complex.mul_conj (criticalGridMultiplier antiperiodic j)).trans
        (by rw [criticalGridMultiplier_normSq,Complex.ofReal_one])
  · intro j _ hj
    exact fun he => hj (criticalGridMultiplier_fixed antiperiodic j he)
  · intro j _
    exact Finset.mem_univ _
  · intro j _
    exact criticalMomentumReflection_involutive antiperiodic j

end CornerActualScan
end IsingInAField
