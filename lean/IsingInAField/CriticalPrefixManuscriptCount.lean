import IsingInAField.CriticalPrefixLogarithmicCount

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Prefix form of display (192), with constants independent of both lengths,
including the rank-one exceptional short side. The longer side is arbitrary. -/
theorem criticalPrefixCross_manuscript_count :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ N : ℕ, 0 < N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {m n : ℕ}, 0 < m → m ≤ n → ∀ {t : ℝ}, 0 < t → t < 1 →
        ((criticalSingularHigh (criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))) t).card : ℝ) ≤
          M*Real.log (2*(m : ℝ))*Real.log (M/t) + C*t^(-(1/(N : ℝ))) := by
  let a := (2 : ℝ)/(Real.log 2)^2
  let b := 16/Real.pi
  let M := max a b
  have hb : 1 ≤ b := by
    unfold b
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hM : 1 ≤ M := hb.trans (le_max_right _ _)
  refine ⟨M,hM,?_⟩
  intro N hN
  obtain ⟨C,hC,h⟩ := criticalPrefixCross_logarithmic_count N hN
  refine ⟨C+1,by positivity,?_⟩
  intro m n hm hmn t ht ht₁
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 ≤ Real.log (2*(m : ℝ)) := Real.log_nonneg (by linarith)
  have hlog : 0 ≤ Real.log (b/t) :=
    Real.log_nonneg ((le_div_iff₀ ht).mpr (by linarith))
  have htlog : Real.log (b/t) ≤ Real.log (M/t) := Real.log_le_log
    (div_pos (zero_lt_one.trans_le hb) ht) (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)
  have hfirst : a*Real.log (2*(m : ℝ))*Real.log (b/t) ≤
      M*Real.log (2*(m : ℝ))*Real.log (M/t) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left a b) hL) hlog).trans ?_
    exact mul_le_mul_of_nonneg_left htlog (mul_nonneg (zero_le_one.trans hM) hL)
  let e := -(1/(N : ℝ))
  have hpow : 0 ≤ t^e := Real.rpow_nonneg ht.le _
  by_cases hm₂ : 2 ≤ m
  · exact (h hm₂ hmn ht ht₁).trans (add_le_add hfirst
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)) hpow))
  · have hm₁ : m=1 := by omega
    let A := criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))
    have hcard : ((criticalSingularHigh A t).card : ℝ) ≤ 1 := by
      have h := criticalSingularHigh_card_le_rank_of_frobenius A A ht.le (by simp; positivity)
      exact_mod_cast (show (criticalSingularHigh A t).card ≤ 1 by
        exact h.trans (by simpa [hm₁] using Matrix.rank_le_card_height A))
    have hpow₁ : 1 ≤ t^e := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁.le
      (neg_nonpos.mpr (by positivity))
    have hbound : (1 : ℝ) ≤ (C+1)*t^e := by
      calc
        _ ≤ C+1 := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow₁
    exact hcard.trans (hbound.trans (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (zero_le_one.trans hM) hL) (hlog.trans htlog))))

end CornerActualScan
end IsingInAField
