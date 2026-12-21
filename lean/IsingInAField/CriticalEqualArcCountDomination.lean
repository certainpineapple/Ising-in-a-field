import IsingInAField.CriticalEqualArcRemainderPower
import IsingInAField.CriticalPrefixCountDomination

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Near zero the normalized physical alternating count is dominated by
any prescribed positive inverse power. -/
theorem criticalEqualArcCross_log_power_count {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ((criticalSingularHigh (criticalEqualArcCross m n) t).card : ℝ) ≤
        D*Real.log (2*(n : ℝ))*t^(-η) := by
  obtain ⟨C,hC,hR⟩ := criticalEqualArcCross_remainder_power hη m
  obtain ⟨K,hK,hH⟩ := criticalHilbertCorner_log_power_count hη
  let D := ((2*(m : ℝ))*K+C/Real.log 2)*2^η
  refine ⟨D,by unfold D; positivity,?_⟩
  intro n hn t ht ht₁
  let A := criticalEqualArcCross m n
  let B := criticalEqualArcHilbertCore m n (n/2) (show 2*(n/2) ≤ n by omega)
  have hsum := criticalSingular_sum_count B (A-B) (show 0 ≤ t/2 by positivity)
    (show 0 ≤ t/2 by positivity)
  rw [show B+(A-B)=A by abel,show t/2+t/2=t by ring] at hsum
  have hR' := hR ⟨n,hn⟩ (t/2) (show 0 < t/2 by positivity) (show t/2 ≤ 1 by linarith)
  have hH' := hH (show 0 < n/2 by omega) (show 0 < t/2 by positivity) (show t/2 ≤ 1 by linarith)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2*(n : ℝ)) := Real.log_le_log (by norm_num)
    (by
      have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
  have hhalf : (0 : ℝ) < ((n/2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n/2 by omega)
  have hL' : Real.log (2*((n/2 : ℕ) : ℝ)) ≤ Real.log (2*(n : ℝ)) :=
    Real.log_le_log (by positivity : 0 < 2*((n/2 : ℕ) : ℝ)) (by
      have h : ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n/2 ≤ n by omega)
      linarith)
  have hcast : ((criticalSingularHigh A t).card : ℝ) ≤
      ((criticalSingularHigh B (t/2)).card : ℝ)+((criticalSingularHigh (A-B) (t/2)).card : ℝ) := by
    exact_mod_cast hsum
  have hB := criticalEqualArcHilbertCore_count m n (n/2) (show 2*(n/2) ≤ n by omega)
    (show 0 ≤ t/2 by positivity)
  change (criticalSingularHigh B (t/2)).card = _ at hB
  rw [hB] at hcast
  push_cast at hcast
  have hScale : (t/2)^(-η) = (2 : ℝ)^η*t^(-η) := by
    rw [Real.div_rpow ht.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simp [div_eq_mul_inv,mul_comm]
  have hH'' := hH'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL' hK) (Real.rpow_nonneg (by positivity) _))
  have hR'' : C*(t/2)^(-η) ≤ (C/Real.log 2)*Real.log (2*(n : ℝ))*(t/2)^(-η) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    exact (show C = (C/Real.log 2)*Real.log 2 by field_simp [h₂.ne']).trans_le
      (mul_le_mul_of_nonneg_left hL (div_nonneg hC h₂.le))
  change ((criticalSingularHigh A t).card : ℝ) ≤ _
  apply hcast.trans
  refine (add_le_add (mul_le_mul_of_nonneg_left hH'' (by positivity : 0 ≤ 2*(m : ℝ))) (hR'.trans hR'')).trans_eq ?_
  rw [hScale]
  unfold D
  ring

end CornerActualScan
end IsingInAField
