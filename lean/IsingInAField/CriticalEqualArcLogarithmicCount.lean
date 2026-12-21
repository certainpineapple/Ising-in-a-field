import IsingInAField.CriticalEqualArcRemainderPower
import IsingInAField.CriticalHilbertLogarithmicCount

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- The logarithmic-plus-power threshold bound for the actual alternating
arc cross block, with fixed arc count m and side length n. -/
theorem criticalEqualArcCross_logarithmic_count (N m : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 < t → t < 1 →
      ((criticalSingularHigh (criticalEqualArcCross m n) t).card : ℝ) ≤
        ((2*(m : ℝ))/(Real.log 2)^2)*Real.log (2*(n : ℝ))*Real.log ((16/Real.pi)/t) +
          C*t^(-(1/(N : ℝ))) := by
  let η := 1/(N : ℝ)
  have hη : 0 < η := by
    unfold η
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨C,hC,hR⟩ := criticalEqualArcCross_remainder_power hη m
  refine ⟨2*(m : ℝ)+C*(2 : ℝ)^η,by positivity,?_⟩
  intro n hn t ht ht₁
  let A := criticalEqualArcCross m n
  let B := criticalEqualArcHilbertCore m n (n/2) (show 2*(n/2) ≤ n by omega)
  have hK : (1 : ℝ) ≤ 8/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hH := criticalHilbertCorner_logarithmic_count
    (show 0 < n/2 by omega) (show 0 < t/2 by positivity)
    (show t/2 ≤ 8/Real.pi by linarith)
  have hR' := hR ⟨n,hn⟩ (t/2) (show 0 < t/2 by positivity) (show t/2 ≤ 1 by linarith)
  have hsum := criticalSingular_sum_count B (A-B) (show 0 ≤ t/2 by positivity)
    (show 0 ≤ t/2 by positivity)
  rw [show B+(A-B)=A by abel,show t/2+t/2=t by ring] at hsum
  have hB := criticalEqualArcHilbertCore_count m n (n/2) (show 2*(n/2) ≤ n by omega)
    (show 0 ≤ t/2 by positivity)
  change (criticalSingularHigh B (t/2)).card = _ at hB
  have hcast : ((criticalSingularHigh A t).card : ℝ) ≤
      ((criticalSingularHigh B (t/2)).card : ℝ)+((criticalSingularHigh (A-B) (t/2)).card : ℝ) := by
    exact_mod_cast hsum
  rw [hB] at hcast
  push_cast at hcast
  have hhalf : (0 : ℝ) < ((n/2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n/2 by omega)
  have hlog : Real.log (2*((n/2 : ℕ) : ℝ)) ≤ Real.log (2*(n : ℝ)) :=
    Real.log_le_log (by positivity) (by
      have h : ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n/2 ≤ n by omega)
      linarith)
  have hW : 0 ≤ Real.log ((8/Real.pi)/(t/2)) :=
    Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hh := hH.trans (add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog hW) (sq_nonneg _)) 1)
  have hscale : (t/2)^(-η) = (2 : ℝ)^η*t^(-η) := by
    rw [Real.div_rpow ht.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simp [div_eq_mul_inv,mul_comm]
  have hT : 1 ≤ t^(-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁.le (neg_nonpos.mpr hη.le)
  have he : (8/Real.pi)/(t/2) = (16/Real.pi)/t := by field_simp; norm_num
  rw [he] at hh
  change ((criticalSingularHigh (A-B) (t/2)).card : ℝ) ≤ C*(t/2)^(-η) at hR'
  rw [hscale] at hR'
  change ((criticalSingularHigh A t).card : ℝ) ≤ _
  apply hcast.trans
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(m : ℝ))) hR').trans ?_
  change (2*(m : ℝ))*(Real.log (2*(n : ℝ))*Real.log ((16/Real.pi)/t)/(Real.log 2)^2+1) +
    C*((2 : ℝ)^η*t^(-η)) ≤
    ((2*(m : ℝ))/(Real.log 2)^2)*Real.log (2*(n : ℝ))*Real.log ((16/Real.pi)/t) +
      (2*(m : ℝ)+C*(2 : ℝ)^η)*t^(-η)
  calc
    _ = ((2*(m : ℝ))/(Real.log 2)^2)*Real.log (2*(n : ℝ))*Real.log ((16/Real.pi)/t) +
        2*(m : ℝ)+C*(2 : ℝ)^η*t^(-η) := by ring
    _ ≤ ((2*(m : ℝ))/(Real.log 2)^2)*Real.log (2*(n : ℝ))*Real.log ((16/Real.pi)/t) +
        2*(m : ℝ)*t^(-η)+C*(2 : ℝ)^η*t^(-η) := by
          have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2*(m : ℝ))
          linarith
    _ = _ := by ring

end CornerActualScan
end IsingInAField
