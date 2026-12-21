import IsingInAField.CriticalPhaseRemainderSummable

open Complex Set

namespace IsingInAField
namespace CornerActualScan

/-- A periodized Fourier error with inverse-power decay is controlled
by the two nearest aliases, uniformly in the grid width. -/
theorem criticalPhase_alias_inverse_power_bound {L r : ℤ} (hr : 0 < r) (hrL : r < L)
    {p : ℕ} (hp : 2 ≤ p) {K : ℝ} (hK : 0 ≤ K)
    (f : ℤ → ℂ) (hf : ∀ j ≠ 0, ‖f j‖ ≤ K/(j.natAbs : ℝ)^p) :
    Summable (fun t : ℤ => ‖f (r+t*L)‖) ∧
      (∑' t : ℤ, ‖f (r+t*L)‖) ≤
        K/(r : ℝ)^p + K/((L-r : ℤ) : ℝ)^p +
          (2*K/(L : ℝ)^p)*(∑' k : ℕ, 1/((k : ℝ)+1)^p) := by
  let u (t : ℤ) := ‖f (r+t*L)‖
  have hL : 0 < L := hr.trans hrL
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  let w (k : ℕ) := (1 : ℝ)/((k : ℝ)+1)^p
  let E := K/(L : ℝ)^p
  have hE : 0 ≤ E := div_nonneg hK (pow_nonneg hLR.le _)
  have hw : Summable w := by
    have h := Real.summable_nat_pow_inv.mpr (show 1 < p by omega)
    simpa [w,Nat.cast_add,one_div] using (summable_nat_add_iff 1).mpr h
  have hmodel : Summable (fun k => E*w k) := hw.mul_left _
  have hb (j a : ℤ) (ha : 0 < a) (hj : a ≤ (j.natAbs : ℤ)) :
      ‖f j‖ ≤ K/(a : ℝ)^p := by
    have hj₀ : j ≠ 0 := by intro h; simp [h] at hj; omega
    have haR : 0 < (a : ℝ) := by exact_mod_cast ha
    have hjR : (a : ℝ) ≤ (j.natAbs : ℝ) := by
      rw [← Int.cast_natCast]
      exact Int.cast_le.mpr hj
    exact (hf j hj₀).trans
      (div_le_div_of_nonneg_left hK (pow_pos haR _)
        (pow_le_pow_left₀ haR.le hjR _))
  have hpos (k : ℕ) : u ((k+1 : ℕ) : ℤ) ≤ E*w k := by
    have ha : 0 < ((k+1 : ℕ) : ℤ)*L := mul_pos (by positivity) hL
    have he : ((k+1 : ℕ) : ℤ)*L ≤ ((r+((k+1 : ℕ) : ℤ)*L).natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (by omega)]
      omega
    have hh := hb (r+((k+1 : ℕ) : ℤ)*L) (((k+1 : ℕ) : ℤ)*L) ha he
    have heq : K/((((k+1 : ℕ) : ℤ)*L : ℤ) : ℝ)^p = E*w k := by
      push_cast
      unfold E w
      rw [mul_pow]
      ring
    exact hh.trans_eq heq
  have hneg (k : ℕ) : u (-((k+2 : ℕ) : ℤ)) ≤ E*w k := by
    have ha : 0 < ((k+1 : ℕ) : ℤ)*L := mul_pos (by positivity) hL
    have hz : r+(-((k+2 : ℕ) : ℤ))*L < 0 := by
      have hh : 0 ≤ (k : ℤ)*L := mul_nonneg (by positivity) hL.le
      push_cast
      nlinarith
    have he : ((k+1 : ℕ) : ℤ)*L ≤ ((r+(-((k+2 : ℕ) : ℤ))*L).natAbs : ℤ) := by
      rw [← Int.natAbs_neg,Int.natAbs_of_nonneg (neg_nonneg.mpr hz.le)]
      push_cast
      nlinarith
    have hh := hb (r+(-((k+2 : ℕ) : ℤ))*L) (((k+1 : ℕ) : ℤ)*L) ha he
    have heq : K/((((k+1 : ℕ) : ℤ)*L : ℤ) : ℝ)^p = E*w k := by
      push_cast
      unfold E w
      rw [mul_pow]
      ring
    exact hh.trans_eq heq
  have hsPos : Summable (fun k : ℕ => u ((k+1 : ℕ) : ℤ)) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpos hmodel
  have hsNeg : Summable (fun k : ℕ => u (-((k+2 : ℕ) : ℤ))) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hneg hmodel
  have hP : Summable (fun k : ℕ => u (k : ℤ)) := (summable_nat_add_iff 1).mp hsPos
  have hM : Summable (fun k : ℕ => u (-(k : ℤ)-1)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add,Nat.cast_one,neg_add_rev,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hsNeg
  have hu : Summable u :=
    Summable.of_nat_of_neg_add_one hP (by simpa [neg_add_rev,add_comm,sub_eq_add_neg] using hM)
  refine ⟨hu,?_⟩
  change (∑' t : ℤ, u t) ≤ _
  have hM' : Summable (fun k : ℕ => u (-(k+1 : ℤ))) := by simpa [sub_eq_add_neg,add_comm] using hM
  rw [tsum_of_nat_of_neg_add_one hP hM']
  have hpSplit := hP.sum_add_tsum_nat_add 1
  have hmSplit := hM.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,Nat.cast_zero,neg_zero,zero_sub] at hpSplit hmSplit
  have hm' : (∑' k : ℕ, u (-(k : ℤ)-1)) =
      u (-1) + ∑' k : ℕ, u (-((k+2 : ℕ) : ℤ)) := by
    rw [← hmSplit]
    congr 1
  have hp' : (∑' k : ℕ, u (k : ℤ)) = u 0+∑' k : ℕ, u ((k+1 : ℕ) : ℤ) := hpSplit.symm
  have h₀ : u 0 ≤ K/(r : ℝ)^p := by
    unfold u
    rw [zero_mul,add_zero]
    exact hb r r hr (by rw [Int.natAbs_of_nonneg hr.le])
  have h₁ : u (-1) ≤ K/((L-r : ℤ) : ℝ)^p := by
    unfold u
    rw [neg_mul,one_mul]
    apply hb (r-L) (L-r) (by omega)
    rw [← Int.natAbs_neg,Int.natAbs_of_nonneg (by omega)]
    omega
  have hma : (∑' k : ℕ, u (-(k+1 : ℤ))) =
      u (-1) + ∑' k : ℕ, u (-((k+2 : ℕ) : ℤ)) := by
    simpa [neg_add,sub_eq_add_neg,add_comm] using hm'
  rw [hp',hma]
  have hpSum := hsPos.tsum_le_tsum hpos hmodel
  have hmSum := hsNeg.tsum_le_tsum hneg hmodel
  rw [tsum_mul_left] at hpSum hmSum
  dsimp [E,w] at hpSum hmSum
  rw [show 2 * K / (L : ℝ)^p = 2 * (K / (L : ℝ)^p) by ring]
  linarith only [h₀,h₁,hpSum,hmSum]

end CornerActualScan
end IsingInAField
