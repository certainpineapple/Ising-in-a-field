import IsingInAField.CriticalPrefixCrossRemainder
import IsingInAField.CriticalHilbertLogarithmicCount

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Power bound on the finite Hilbert count with precisely logarithmic
dependence on the side length. -/
theorem criticalHilbertCorner_log_power_count {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {m : ℕ}, 0 < m → ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ((Finset.univ.filter (fun i => t < criticalHilbertEigenvalue m i)).card : ℝ) ≤
        D*Real.log (2*(m : ℝ))*t^(-η) := by
  let K := 8/Real.pi
  let a := (Real.log 2)^2
  let D := (Real.log K+1/η)/a + 1/Real.log 2
  have hK : 1 ≤ K := by
    unfold K
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have ha : 0 < a := by unfold a; exact sq_pos_of_pos (Real.log_pos (by norm_num))
  have hD : 0 ≤ D := by
    unfold D
    exact add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg hK) (by positivity)) ha.le)
      (one_div_nonneg.mpr (Real.log_nonneg (by norm_num)))
  refine ⟨D,hD,?_⟩
  intro m hm t ht ht₁
  have hlog := criticalHilbertCorner_logarithmic_count hm ht (ht₁.trans hK)
  let B := Real.log (2*(m : ℝ))
  have htP := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (neg_nonpos.mpr hη.le)
  have hn : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB : Real.log 2 ≤ B := Real.log_le_log (by norm_num) (by linarith)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB₀ : 0 ≤ B := h₂.le.trans hB
  have hlt : -Real.log t ≤ t^(-η)/η := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-η))
    rw [Real.log_rpow ht] at h
    apply (le_div_iff₀ hη).mpr
    nlinarith only [h]
  change _ ≤ D*B*t^(-η)
  apply hlog.trans
  change B*Real.log (K/t)/a+1 ≤ _
  rw [Real.log_div (zero_lt_one.trans_le hK).ne' ht.ne']
  have hsum : Real.log K-Real.log t ≤ (Real.log K+1/η)*t^(-η) := by
    have h := le_mul_of_one_le_right (Real.log_nonneg hK) htP
    calc
      _ ≤ Real.log K+t^(-η)/η := by linarith
      _ ≤ Real.log K*t^(-η)+t^(-η)/η := add_le_add_right h _
      _ = _ := by ring
  have hOne : 1 ≤ (1/Real.log 2)*B*t^(-η) := by
    have h : 1 ≤ (1/Real.log 2)*B := by rw [one_div_mul_eq_div,le_div_iff₀ h₂,one_mul]; exact hB
    exact h.trans (le_mul_of_one_le_right (zero_le_one.trans h) htP)
  calc
    _ ≤ B*((Real.log K+1/η)*t^(-η))/a + (1/Real.log 2)*B*t^(-η) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hB₀) ha.le) hOne
    _ = _ := by unfold D; ring

/-- Near zero the normalized physical prefix count is dominated by
any prescribed positive inverse power. -/
theorem criticalPrefixCross_log_power_count {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {m n : ℕ}, 2 ≤ m → m ≤ n → ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ((criticalSingularHigh (criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))) t).card : ℝ) ≤
        D*Real.log (2*(m : ℝ))*t^(-η) := by
  obtain ⟨C,hC,hR⟩ := criticalPrefixCross_remainder_power hη
  obtain ⟨K,hK,hH⟩ := criticalHilbertCorner_log_power_count hη
  let D := (2*K+C/Real.log 2)*2^η
  refine ⟨D,by unfold D; positivity,?_⟩
  intro m n hm hn t ht ht₁
  let A := criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))
  let B := criticalPrefixHilbertCore (show 2*(m/2) ≤ m by omega)
    (show 2*(m/2) ≤ n by omega)
  have hsum := criticalSingular_sum_count B (A-B) (show 0 ≤ t/2 by positivity)
    (show 0 ≤ t/2 by positivity)
  rw [show B+(A-B)=A by abel,show t/2+t/2=t by ring] at hsum
  have hR' := hR hm hn (show 0 < t/2 by positivity) (show t/2 ≤ 1 by linarith)
  have hH' := hH (show 0 < m/2 by omega) (show 0 < t/2 by positivity) (show t/2 ≤ 1 by linarith)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2*(m : ℝ)) := Real.log_le_log (by norm_num)
    (by
      have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
  have hhalf : (0 : ℝ) < ((m/2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m/2 by omega)
  have hL' : Real.log (2*((m/2 : ℕ) : ℝ)) ≤ Real.log (2*(m : ℝ)) :=
    Real.log_le_log (by positivity : 0 < 2*((m/2 : ℕ) : ℝ)) (by
      have h : ((m/2 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show m/2 ≤ m by omega)
      linarith)
  have hcast : ((criticalSingularHigh A t).card : ℝ) ≤
      ((criticalSingularHigh B (t/2)).card : ℝ)+((criticalSingularHigh (A-B) (t/2)).card : ℝ) := by
    exact_mod_cast hsum
  have hB := criticalPrefixHilbertCore_count (show 2*(m/2) ≤ m by omega)
    (show 2*(m/2) ≤ n by omega) (show 0 ≤ t/2 by positivity)
  change (criticalSingularHigh B (t/2)).card = _ at hB
  rw [hB,Nat.cast_mul,Nat.cast_ofNat] at hcast
  have hScale : (t/2)^(-η) = (2 : ℝ)^η*t^(-η) := by
    rw [Real.div_rpow ht.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simp [div_eq_mul_inv,mul_comm]
  have hH'' := hH'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL' hK) (Real.rpow_nonneg (by positivity) _))
  have hR'' : C*(t/2)^(-η) ≤ (C/Real.log 2)*Real.log (2*(m : ℝ))*(t/2)^(-η) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    exact (show C = (C/Real.log 2)*Real.log 2 by field_simp [h₂.ne']).trans_le
      (mul_le_mul_of_nonneg_left hL (div_nonneg hC h₂.le))
  change ((criticalSingularHigh A t).card : ℝ) ≤ _
  apply hcast.trans
  refine (add_le_add (mul_le_mul_of_nonneg_left hH'' (by norm_num)) (hR'.trans hR'')).trans_eq ?_
  rw [hScale]
  unfold D
  ring

end CornerActualScan
end IsingInAField
