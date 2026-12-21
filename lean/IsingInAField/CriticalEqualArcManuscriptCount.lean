import IsingInAField.CriticalEqualArcLogarithmicCount

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Display (192) for the actual alternating arcs with the manuscript's
same constant C_m outside and inside the logarithm, independent of N.
The one-site arc length is included via its finite number of modes. -/
theorem criticalEqualArcCross_manuscript_count (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ N : ℕ, 0 < N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ {t : ℝ}, 0 < t → t < 1 →
        ((criticalSingularHigh (criticalEqualArcCross m n) t).card : ℝ) ≤
          M*Real.log (2*(n : ℝ))*Real.log (M/t) + C*t^(-(1/(N : ℝ))) := by
  let a := (2*(m : ℝ))/(Real.log 2)^2
  let b := 16/Real.pi
  let M := max a b
  have hb : 1 ≤ b := by
    unfold b
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hM : 1 ≤ M := hb.trans (le_max_right _ _)
  refine ⟨M,hM,?_⟩
  intro N hN
  obtain ⟨C,hC,h⟩ := criticalEqualArcCross_logarithmic_count N m hN
  refine ⟨C+m,by positivity,?_⟩
  intro n hn t ht ht₁
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log (2*(n : ℝ)) := Real.log_nonneg (by linarith)
  have hlog : 0 ≤ Real.log (b/t) :=
    Real.log_nonneg ((le_div_iff₀ ht).mpr (by linarith))
  have htlog : Real.log (b/t) ≤ Real.log (M/t) := Real.log_le_log
    (div_pos (zero_lt_one.trans_le hb) ht) (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)
  have hfirst : a*Real.log (2*(n : ℝ))*Real.log (b/t) ≤
      M*Real.log (2*(n : ℝ))*Real.log (M/t) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left a b) hL) hlog).trans ?_
    exact mul_le_mul_of_nonneg_left htlog (mul_nonneg (zero_le_one.trans hM) hL)
  let e := -(1/(N : ℝ))
  have hpow : 0 ≤ t^e := Real.rpow_nonneg ht.le _
  by_cases hn₂ : 2 ≤ n
  · exact (h hn₂ ht ht₁).trans (add_le_add hfirst
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg m)) hpow))
  · have hn₁ : n=1 := by omega
    have hcard : ((criticalSingularHigh (criticalEqualArcCross m n) t).card : ℝ) ≤ m := by
      have h := Finset.card_le_univ (criticalSingularHigh (criticalEqualArcCross m n) t)
      exact_mod_cast (show (criticalSingularHigh (criticalEqualArcCross m n) t).card ≤ m by
        simpa [hn₁] using h)
    have hpow₁ : 1 ≤ t^e := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁.le
      (neg_nonpos.mpr (by positivity))
    have hbound : (m : ℝ) ≤ (C+m)*t^e := by
      calc
        _ ≤ C+m := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow₁
    exact hcard.trans (hbound.trans (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (zero_le_one.trans hM) hL) (hlog.trans htlog))))

end CornerActualScan
end IsingInAField
