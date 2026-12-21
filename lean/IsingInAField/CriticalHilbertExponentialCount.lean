import IsingInAField.CriticalHilbertTailCount

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- The number of actual Hilbert corner singular values above the
exponential threshold is at most the zero-based rank parameter. -/
theorem criticalHilbertCorner_exponential_count {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    let hH := (criticalHilbertCorner_posSemidef n).isHermitian
    (Finset.univ.filter (fun j : Fin n =>
      (8/Real.pi) * Real.exp (-(Real.log 2)^2 * r / Real.log (2*n)) <
        hH.eigenvalues j)).card ≤ r := by
  classical
  dsimp only
  let b := Nat.log 2 n+1
  let d := r/b
  have hb : 0 < b := by simp [b]
  have hbd : b*d ≤ r := Nat.mul_div_le r b
  have hdiv : r < b*(d+1) := by
    have h := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (r/b))
    simpa only [Nat.mul_comm] using h
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnℝ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : (b : ℝ)*Real.log 2 ≤ Real.log (2*n) := by
    have hpow : (2:ℝ)^(Nat.log 2 n) ≤ n := by
      exact_mod_cast Nat.pow_log_le_self 2 hn
    have hh := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hh
    rw [Real.log_mul (by norm_num) hnℝ.ne']
    dsimp [b]
    push_cast
    linarith
  have hlogpos : 0 < Real.log (2*(n : ℝ)) :=
    (mul_pos (by exact_mod_cast hb) hℓ).trans_le hlog
  have hexp : (Real.log 2)^2 * (r : ℝ) / Real.log (2*n) ≤
      ((d : ℝ)+1)*Real.log 2 := by
    apply (div_le_iff₀ hlogpos).mpr
    have hh : (r : ℝ) ≤ (b : ℝ)*((d : ℝ)+1) := by
      exact_mod_cast hdiv.le
    calc
      _ ≤ (Real.log 2)^2 * ((b : ℝ)*((d : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = (((d : ℝ)+1)*Real.log 2) * ((b : ℝ)*Real.log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hK : (4/Real.pi)*(1/2 : ℝ)^d ≤
      (8/Real.pi)*Real.exp (-(Real.log 2)^2*r/Real.log (2*n)) := by
    have hh : (1/2 : ℝ)^d = 2*Real.exp (-(((d : ℝ)+1)*Real.log 2)) := by
      rw [show -(((d : ℝ)+1)*Real.log 2) = -(d : ℝ)*Real.log 2 + -(Real.log 2) by ring,
        Real.exp_add,Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ)<2)]
      rw [show -(d : ℝ)*Real.log 2 = -((d : ℝ)*Real.log 2) by ring, Real.exp_neg,
        ← Real.log_pow,Real.exp_log (by positivity : (0 : ℝ)<2^d),div_pow]
      ring
    rw [hh, show (4/Real.pi)*(2*Real.exp (-(((d : ℝ)+1)*Real.log 2))) =
      (8/Real.pi)*Real.exp (-(((d : ℝ)+1)*Real.log 2)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith only [hexp, show -(Real.log 2)^2*(r : ℝ)/Real.log (2*n) =
      -((Real.log 2)^2*(r : ℝ)/Real.log (2*n)) by ring]
  apply le_trans (Finset.card_le_card ?_) ((criticalHilbertCorner_tail_count n d).trans hbd)
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK.trans_lt (Finset.mem_filter.mp hj).2⟩

end CornerActualScan
end IsingInAField
