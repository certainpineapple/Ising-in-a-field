import IsingInAField.CriticalGridPoisson
import IsingInAField.CriticalGridZeta

namespace IsingInAField
namespace CornerActualScan

private theorem criticalInvFourth_int_hasSum :
    HasSum (fun r : ℤ => 1 / (r.natAbs : ℝ)^4) (Real.pi^4/45) := by
  have h := hasSum_zeta_four
  have ht : HasSum (fun r : ℕ => 1 / ((r+1 : ℕ) : ℝ)^4) (Real.pi^4/90) := by
    simpa using (hasSum_nat_add_iff' 1).2 h
  have hn : HasSum (fun r : ℕ => 1 / ((Int.negSucc r).natAbs : ℝ)^4) (Real.pi^4/90) := ht
  have H := HasSum.of_nat_of_neg_add_one (f := fun r : ℤ => 1 / (r.natAbs : ℝ)^4) h hn
  rwa [show Real.pi^4/90 + Real.pi^4/90 = Real.pi^4/45 by ring] at H

private theorem criticalGridPhase_natAbs (anti : Bool) (t : ℤ) :
    (if anti then (-1 : ℝ)^t else 1) = (if anti then (-1 : ℝ)^t.natAbs else 1) := by
  cases anti
  · rfl
  · cases t with
    | ofNat k => simp
    | negSucc k =>
      change (-1 : ℝ) ^ (-(↑(k+1) : ℤ)) = (-1 : ℝ)^(k+1)
      rw [zpow_neg,zpow_natCast,← inv_pow]
      simp

/-- The actual two grid sums have respectively the universal corrections
π/(12L) and -π/(6L), with a common absolute cubic remainder bound. -/
theorem criticalGridTopEnergy_expansion :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℕ), 0 < L → ∀ anti : Bool,
      |criticalGridTopEnergy L anti - (L : ℝ)/2 * criticalDispersionCosineCoeff 0 -
        (if anti then Real.pi/(12*(L : ℝ)) else -Real.pi/(6*(L : ℝ)))|
        ≤ K/(L : ℝ)^3 := by
  obtain ⟨C,hC,hR⟩ := criticalDispersionCosineCoeff_remainder_bound
  refine ⟨C*Real.pi^4/90,by positivity,?_⟩
  intro L hL anti
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  let A := (L : ℝ)/2 * criticalDispersionCosineCoeff 0
  let phase (t : ℤ) : ℝ := if anti then (-1)^t else 1
  let r (t : ℤ) := ((L : ℤ)*t).natAbs
  have hr (t : ℤ) : r t = L*t.natAbs := by
    simp [r,Int.natAbs_mul]
  let F (t : ℤ) := (L : ℝ)/2 * phase t * criticalDispersionCosineCoeff (r t)
  let G (t : ℤ) := criticalZetaTerm anti t.natAbs * (-(1 / (2*Real.pi*(L : ℝ))))
  have hF : HasSum F (criticalGridTopEnergy L anti) := criticalGridTopEnergy_hasSum hL anti
  have hG : HasSum G (if anti then Real.pi/(12*(L : ℝ)) else -Real.pi/(6*(L : ℝ))) := by
    convert (criticalZeta_int_hasSum anti).mul_right (-(1 / (2*Real.pi*(L : ℝ)))) using 1
    cases anti <;> simp only [Bool.false_eq_true,if_false,if_true] <;> field_simp <;> ring
  have hA : HasSum (fun t : ℤ => if t = 0 then A else 0) A := hasSum_ite_eq 0 A
  have hb := criticalInvFourth_int_hasSum.mul_left (C/(2*(L : ℝ)^3))
  have H := (hF.sub hA).sub hG
  have hB := H.norm_le_of_bounded hb
  rw [Real.norm_eq_abs,show C/(2*(L : ℝ)^3)*(Real.pi^4/45) =
    (C*Real.pi^4/90)/(L : ℝ)^3 by ring] at hB
  apply hB
  intro t
  by_cases ht : t = 0
  · subst t
    simp [F,phase,r,A,G,criticalZetaTerm]
  · have ht' : t.natAbs > 0 := Nat.pos_of_ne_zero (by simpa using ht)
    have hrt : 0 < r t := by rw [hr]; exact Nat.mul_pos hL ht'
    have htR : (t.natAbs : ℝ) ≠ 0 := by exact_mod_cast ht'.ne'
    have hphase : |phase t| = 1 := by
      unfold phase
      rw [criticalGridPhase_natAbs]
      cases anti <;> simp [abs_pow]
    have hGterm : G t = -((L : ℝ)/2 * phase t * (1/(Real.pi*(r t : ℝ)^2))) := by
      simp only [G,criticalZetaTerm,hr,Nat.cast_mul]
      rw [show (if anti then (-1 : ℝ)^t.natAbs else 1) = phase t
        by exact (criticalGridPhase_natAbs anti t).symm]
      field_simp
      ring
    have hE : F t - (if t = 0 then A else 0) - G t =
        (L : ℝ)/2 * phase t *
          (criticalDispersionCosineCoeff (r t) + 1/(Real.pi*(r t : ℝ)^2)) := by
      rw [if_neg ht,hGterm]
      dsimp [F]
      ring
    change ‖F t - (if t = 0 then A else 0) - G t‖ ≤ _
    rw [hE,Real.norm_eq_abs,abs_mul,abs_mul,hphase,mul_one,abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hR (r t) hrt) (by positivity)).trans_eq ?_
    rw [hr,Nat.cast_mul]
    field_simp
    ring

end CornerActualScan
end IsingInAField
