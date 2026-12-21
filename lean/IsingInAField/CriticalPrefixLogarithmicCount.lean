import IsingInAField.CriticalPrefixCrossRemainder
import IsingInAField.CriticalHilbertLogarithmicCount

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Manuscript threshold count for the actual prefix phase crossing
block, with the short side as row length. -/
theorem criticalPrefixCross_logarithmic_count (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m n : ℕ}, 2 ≤ m → m ≤ n → ∀ {t : ℝ}, 0 < t → t < 1 →
      ((criticalSingularHigh (criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))) t).card : ℝ) ≤
        (2/(Real.log 2)^2)*Real.log (2*(m : ℝ))*Real.log ((16/Real.pi)/t) +
          C*t^(-(1/(N : ℝ))) := by
  let η := 1/(N : ℝ)
  have hη : 0 < η := by
    unfold η
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨C,hC,hR⟩ := criticalPrefixCross_remainder_power hη
  refine ⟨2+C*(2 : ℝ)^η,by positivity,?_⟩
  intro m n hm hn t ht ht₁
  let A := criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))
  let B := criticalPrefixHilbertCore (show 2*(m/2) ≤ m by omega)
    (show 2*(m/2) ≤ n by omega)
  have hK : (1 : ℝ) ≤ 8/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hH := criticalHilbertCorner_logarithmic_count
    (show 0 < m/2 by omega) (show 0 < t/2 by positivity)
    (show t/2 ≤ 8/Real.pi by linarith)
  have hR' := hR hm hn (show 0 < t/2 by positivity) (show t/2 ≤ 1 by linarith)
  have hsum := criticalSingular_sum_count B (A-B) (show 0 ≤ t/2 by positivity)
    (show 0 ≤ t/2 by positivity)
  rw [show B+(A-B)=A by abel,show t/2+t/2=t by ring] at hsum
  have hB := criticalPrefixHilbertCore_count (show 2*(m/2) ≤ m by omega)
    (show 2*(m/2) ≤ n by omega) (show 0 ≤ t/2 by positivity)
  change (criticalSingularHigh B (t/2)).card = _ at hB
  have hcast : ((criticalSingularHigh A t).card : ℝ) ≤
      ((criticalSingularHigh B (t/2)).card : ℝ)+((criticalSingularHigh (A-B) (t/2)).card : ℝ) := by
    exact_mod_cast hsum
  rw [hB,Nat.cast_mul,Nat.cast_ofNat] at hcast
  have hhalf : (0 : ℝ) < ((m/2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m/2 by omega)
  have hlog : Real.log (2*((m/2 : ℕ) : ℝ)) ≤ Real.log (2*(m : ℝ)) :=
    Real.log_le_log (by positivity) (by
      have h : ((m/2 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show m/2 ≤ m by omega)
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
  rw [hscale] at hR'
  change ((criticalSingularHigh A t).card : ℝ) ≤ _
  apply hcast.trans
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) hR').trans ?_
  change 2*(Real.log (2*(m : ℝ))*Real.log ((16/Real.pi)/t)/(Real.log 2)^2+1) +
    C*((2 : ℝ)^η*t^(-η)) ≤
    (2/(Real.log 2)^2)*Real.log (2*(m : ℝ))*Real.log ((16/Real.pi)/t) +
      (2+C*(2 : ℝ)^η)*t^(-η)
  calc
    _ = (2/(Real.log 2)^2)*Real.log (2*(m : ℝ))*Real.log ((16/Real.pi)/t) +
        2+C*(2 : ℝ)^η*t^(-η) := by ring
    _ ≤ (2/(Real.log 2)^2)*Real.log (2*(m : ℝ))*Real.log ((16/Real.pi)/t) +
        2*t^(-η)+C*(2 : ℝ)^η*t^(-η) := by linarith only [hT]
    _ = _ := by ring

end CornerActualScan
end IsingInAField
