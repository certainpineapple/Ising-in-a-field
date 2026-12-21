import IsingInAField.CriticalMomentumGrid
import Mathlib.Analysis.Fourier.AddCircle

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Sampling the Fourier character on the actual periodic or midpoint grid
kills all frequencies which are not multiples of the width. -/
theorem criticalMomentum_fourier_sum {L : ℕ} (hL : 0 < L) (anti : Bool) (r : ℤ) :
    (∑ j : Fin L, fourier r (criticalMomentumAngle anti j : AddCircle (2*Real.pi))) =
      if (L : ℤ) ∣ r then (L : ℂ) *
        (if anti then (-1 : ℂ) ^ (r / (L : ℤ)) else 1) else 0 := by
  let b : ℂ := 2 * Real.pi * Complex.I * (r : ℂ) / (L : ℂ)
  let z := Complex.exp b
  let w := Complex.exp (if anti then b/2 else 0)
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hmode (j : Fin L) :
      fourier r (criticalMomentumAngle anti j : AddCircle (2*Real.pi)) = w*z^j.val := by
    rw [fourier_coe_apply, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    cases anti <;>
      simp only [criticalMomentumAngle,b,Bool.false_eq_true,if_false,if_true,Complex.ofReal_div,
        Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,Complex.ofReal_add,
        Complex.ofReal_zero] <;> field_simp <;> ring
  simp_rw [hmode,← Finset.mul_sum]
  by_cases hd : (L : ℤ) ∣ r
  · rw [if_pos hd]
    obtain ⟨t, rfl⟩ := hd
    have hb : b = (t : ℂ) * (2*Real.pi*Complex.I) := by
      dsimp [b]
      push_cast
      field_simp
      ring
    have hz : z = 1 := by
      change Complex.exp b = 1
      rw [hb,Complex.exp_int_mul_two_pi_mul_I]
    have hdiv : ((L : ℤ) * t) / (L : ℤ) = t := Int.mul_ediv_cancel_left _ (by exact_mod_cast hL.ne')
    have hw : w = (if anti then (-1 : ℂ) ^ t else 1) := by
      cases anti
      · simp [w]
      · simp only [w,if_true]
        rw [hb,show (t : ℂ) * (2*Real.pi*Complex.I) / 2 = (t : ℂ)*(Real.pi*Complex.I) by ring,
          Complex.exp_int_mul,Complex.exp_pi_mul_I]
    rw [hdiv]
    cases anti <;> simp [hz,hw,mul_comm]
  · rw [if_neg hd]
    have hz : z ≠ 1 := by
      intro he
      change Complex.exp b = 1 at he
      rw [← Complex.exp_zero] at he
      obtain ⟨t, ht⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
      have hmul : (r : ℂ) = (L : ℂ) * (t : ℂ) := by
        dsimp [b] at ht
        rw [zero_add] at ht
        field_simp at ht
        apply mul_left_cancel₀ (by simp [hp] : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0)
        convert ht using 1 <;> ring
      exact hd ⟨t, by exact_mod_cast hmul⟩
    have hpow : z^L = 1 := by
      change (Complex.exp b)^L = 1
      rw [← Complex.exp_nat_mul]
      have he : (L : ℂ)*b = (r : ℂ) * (2*Real.pi*Complex.I) := by
        dsimp [b]
        field_simp
        ring
      rw [he,Complex.exp_int_mul_two_pi_mul_I]
    rw [Fin.sum_univ_eq_sum_range (fun j => z^j),geom_sum_eq hz,hpow,sub_self,zero_div,mul_zero]

end CornerActualScan
end IsingInAField
