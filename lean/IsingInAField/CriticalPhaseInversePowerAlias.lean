import IsingInAField.CriticalPhaseAliasTail
import IsingInAField.CriticalPhaseFarPower

open Complex

namespace IsingInAField
namespace CornerActualScan

/-- Split an absolutely convergent integer alias sum into its two
nearest terms and the two paired tails. -/
theorem criticalAlias_tsum_split {F : ℤ → ℂ} (hF : Summable F) :
    (∑' t : ℤ, F t) = F 0+F (-1)+∑' k : ℕ, (F (k+1 : ℕ)+F (-((k+2 : ℕ) : ℤ))) := by
  have hP : Summable (fun k : ℕ => F (k : ℤ)) := hF.comp_injective Nat.cast_injective
  have hinj : Function.Injective (fun k : ℕ => -(k+1 : ℤ)) := by
    intro x y h
    change -((x : ℤ)+1) = -((y : ℤ)+1) at h
    omega
  have hM : Summable (fun k : ℕ => F (-(k+1 : ℤ))) := hF.comp_injective hinj
  have hp0 := hP.sum_add_tsum_nat_add 1
  have hm0 := hM.sum_add_tsum_nat_add 1
  have hp1 := (summable_nat_add_iff 1).mpr hP
  have hm1 := (summable_nat_add_iff 1).mpr hM
  rw [tsum_of_nat_of_neg_add_one hP hM,← hp0,← hm0]
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_add]
  have he (k : ℕ) : -(((k+1 : ℕ) : ℤ)+1) = -((k+2 : ℕ) : ℤ) := by push_cast; ring
  have hadd := hp1.tsum_add hm1
  simp only [he] at hadd ⊢
  rw [hadd]
  abel

/-- Exact nearest/far splitting of an inverse power on the midpoint
grid. The far term is the analytic profile evaluated at r/L. -/
theorem criticalPhase_inverse_power_alias_split {L r : ℤ} (hr : 0 < r) (hrL : r < L)
    {p : ℕ} (hp : 2 ≤ p) :
    (∑' t : ℤ, (-1 : ℂ)^t * ((r+t*L : ℤ) : ℂ)⁻¹^p) =
      (r : ℂ)⁻¹^p - (((r-L : ℤ) : ℂ)⁻¹^p) +
      (L : ℂ)⁻¹^p * criticalPhaseFarPower p ((r : ℂ)/(L : ℂ)) := by
  let f (j : ℤ) : ℂ := (j : ℂ)⁻¹^p
  let F (t : ℤ) : ℂ := (-1 : ℂ)^t * f (r+t*L)
  have hnorm (j : ℤ) : ‖f j‖ = 1/(j.natAbs : ℝ)^p := by
    unfold f
    rw [norm_pow,norm_inv,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
      Int.cast_natAbs,Int.cast_abs,one_div,inv_pow]
  have hu := (criticalPhase_alias_inverse_power_bound hr hrL hp zero_le_one f
    (fun j _ => (hnorm j).le)).1
  have hS : Summable F := by
    apply Summable.of_norm_bounded _ hu
    intro t
    have hsign : ‖(-1 : ℂ)^t‖ = 1 := by simp
    simp [F,norm_mul,hsign]
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (hr.trans hrL).ne'
  change (∑' t : ℤ, F t) = _
  rw [criticalAlias_tsum_split hS]
  have h₀ : F 0 = (r : ℂ)⁻¹^p := by simp [F,f]
  have h₁ : F (-1) = -(((r-L : ℤ) : ℂ)⁻¹^p) := by
    simp [F,f,zpow_neg_one,sub_eq_add_neg]
  have htail (k : ℕ) : F ((k+1 : ℕ) : ℤ)+F (-((k+2 : ℕ) : ℤ)) =
      (L : ℂ)⁻¹^p*criticalPhaseFarPowerTerm p k ((r : ℂ)/(L : ℂ)) := by
    unfold F f criticalPhaseFarPowerTerm
    have hcast (j : ℤ) : ((r+j*L : ℤ) : ℂ) =
      (L : ℂ)*((r : ℂ)/(L : ℂ)+(j : ℂ)) := by
      push_cast
      field_simp
    rw [hcast,hcast,mul_inv_rev,mul_inv_rev,mul_pow,mul_pow,zpow_natCast,zpow_neg,zpow_natCast]
    rw [← inv_pow,inv_neg,inv_one]
    push_cast
    simp only [sub_eq_add_neg]
    ring
  rw [h₀,h₁]
  simp_rw [htail,tsum_mul_left]
  simp only [sub_eq_add_neg,criticalPhaseFarPower]

end CornerActualScan
end IsingInAField
