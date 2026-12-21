import IsingInAField.CriticalMomentumFourierSum

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_weighted_geom (z : ℂ) (n : ℕ) :
    (1-z) * (∑ j ∈ Finset.range n, (j : ℂ)*z^j) =
      (∑ j ∈ Finset.range n, z^j) - (n : ℂ)*z^n + z^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ,pow_succ,mul_add,ih]
    ring

/-- The imaginary affine part of the Majorana symbol gives the exact
cosecant kernel on the midpoint momentum grid. -/
theorem criticalPhase_affine_fourier {L : ℕ} (hL : 0 < L) (r : ℤ)
    (hr : ¬ (L : ℤ) ∣ r) :
    (L : ℂ)⁻¹ * (∑ j : Fin L,
      (Complex.I * ((1-criticalMomentumAngle true j/Real.pi : ℝ) : ℂ)) *
        fourier r (criticalMomentumAngle true j : AddCircle (2*Real.pi))) =
      -((L : ℂ) * (Real.sin ((r : ℝ)*Real.pi/(L : ℝ)) : ℂ))⁻¹ := by
  let a : ℝ := (r : ℝ)*Real.pi/(L : ℝ)
  let w := Complex.exp ((a : ℂ)*Complex.I)
  let z := Complex.exp (2*(a : ℂ)*Complex.I)
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hs (j : Fin L) :
      fourier r (criticalMomentumAngle true j : AddCircle (2*Real.pi)) = w*z^j.val := by
    rw [fourier_coe_apply,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    simp only [criticalMomentumAngle,a,if_true,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_intCast,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_ofNat]
    field_simp
    ring
  have hpow : z^L = 1 := by
    rw [← Complex.exp_nat_mul]
    have he : (L : ℂ) * (2*(a : ℂ)*Complex.I) = (r : ℂ)*(2*Real.pi*Complex.I) := by
      simp only [a,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_intCast,
        Complex.ofReal_natCast]
      field_simp
      ring
    rw [he,Complex.exp_int_mul_two_pi_mul_I]
  have hg := criticalMomentum_fourier_sum hL true r
  rw [if_neg hr] at hg
  simp_rw [hs,← Finset.mul_sum] at hg
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hsum : ∑ j : Fin L, z^j.val = 0 := (mul_eq_zero.mp hg).resolve_left hw
  have hz : z ≠ 1 := by
    intro h
    apply hL'
    simpa [h] using hsum
  have hwgeom := critical_weighted_geom z L
  rw [← Fin.sum_univ_eq_sum_range (fun j => (j : ℂ)*z^j),
    ← Fin.sum_univ_eq_sum_range (fun j => z^j),hsum,hpow] at hwgeom
  have hweighted : (1-z) * (∑ j : Fin L, (j.val : ℂ)*z^j.val) = -(L : ℂ) := by
    linear_combination hwgeom
  have hlinear (j : Fin L) :
      ((1-criticalMomentumAngle true j/Real.pi : ℝ) : ℂ) =
        (1-(L : ℂ)⁻¹) - (2/(L : ℂ))*(j.val : ℂ) := by
    simp only [criticalMomentumAngle,if_true,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    field_simp
    ring
  have hterm (j : Fin L) :
      (Complex.I * ((1-criticalMomentumAngle true j/Real.pi : ℝ) : ℂ)) *
        fourier r (criticalMomentumAngle true j : AddCircle (2*Real.pi)) =
        (Complex.I*w*(1-(L : ℂ)⁻¹))*z^j.val -
          (Complex.I*w*(2/(L : ℂ)))*((j.val : ℂ)*z^j.val) := by
    rw [hs,hlinear]
    ring
  simp_rw [hterm,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,mul_zero,zero_sub]
  have hsin : 1-z = -(2*Complex.I*w*(Real.sin a : ℂ)) := by
    have hc := Complex.exp_mul_I (a : ℂ)
    have hsine : w - w⁻¹ = 2*Complex.I*(Real.sin a : ℂ) := by
      change Complex.exp ((a : ℂ)*Complex.I) -
        (Complex.exp ((a : ℂ)*Complex.I))⁻¹ = _
      rw [← Complex.exp_neg,← neg_mul,Complex.exp_mul_I (-(a : ℂ)),hc,
        Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
      ring
    have hz' : z = w*w := by
      change Complex.exp (2*(a : ℂ)*Complex.I) =
        Complex.exp ((a : ℂ)*Complex.I)*Complex.exp ((a : ℂ)*Complex.I)
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      1-z = -(w-w⁻¹)*w := by
        rw [hz',neg_mul,sub_mul,inv_mul_cancel₀ hw]
        ring
      _ = _ := by rw [hsine]; ring
  have hsn : (Real.sin a : ℂ) ≠ 0 := by
    intro hh
    rw [hh,mul_zero,neg_zero,sub_eq_zero] at hsin
    exact hz hsin.symm
  have hde : 1-z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hsplit : (∑ j : Fin L, (j.val : ℂ)*z^j.val) = -(L : ℂ)/(1-z) :=
    (eq_div_iff hde).2 (by simpa only [mul_comm] using hweighted)
  rw [hsplit,hsin]
  change _ = -((L : ℂ)*(Real.sin a : ℂ))⁻¹
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hsn' : Complex.sin (a : ℂ) ≠ 0 := by rwa [← Complex.ofReal_sin]
  field_simp [hL',hw,hI,hsn,hsn']
  ring_nf
  have hc : Complex.I * w * (L : ℂ) * Complex.sin (a : ℂ) *
      Complex.I⁻¹ * w⁻¹ * (L : ℂ)⁻¹ * (Complex.sin (a : ℂ))⁻¹ =
      (Complex.I * Complex.I⁻¹) * (w*w⁻¹) * ((L : ℂ)*(L : ℂ)⁻¹) *
        (Complex.sin (a : ℂ) * (Complex.sin (a : ℂ))⁻¹) := by ring
  rw [hc,mul_inv_cancel₀ hI,mul_inv_cancel₀ hw,mul_inv_cancel₀ hL',mul_inv_cancel₀ hsn']
  norm_num

end CornerActualScan
end IsingInAField
