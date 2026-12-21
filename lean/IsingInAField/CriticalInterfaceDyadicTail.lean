import IsingInAField.CriticalInterfaceDyadic
import IsingInAField.CriticalHilbertRankOneBound

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_interface_inverse_square_tail {N : ℕ} (hN : 0 < N) (m : ℕ) :
    (∑ j : Fin m, if N ≤ j.val then (1/((j.val : ℝ)+1))^2 else 0) ≤ 1/(N : ℝ) := by
  let w (i : ℕ) : ℝ := if N ≤ i then (1/((i : ℝ)+1))^2 else 0
  have hsum (k : ℕ) :
      (∑ j ∈ Finset.range k, w j) ≤ 1/(N : ℝ) - 1/(max N k : ℕ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      by_cases hk : N ≤ k
      · have hR : 0 < (k : ℝ) := by exact_mod_cast (hN.trans_le hk)
        have hd : (1/((k : ℝ)+1))^2 ≤ 1/(k : ℝ)-1/((k : ℝ)+1) := by
          have hp : 0 < (k : ℝ)+1 := by positivity
          rw [show 1/(k : ℝ)-1/((k : ℝ)+1) = 1/((k : ℝ)*((k : ℝ)+1)) by
            field_simp [hR.ne',hp.ne']]
          rw [div_pow,one_pow,pow_two]
          exact one_div_le_one_div_of_le (mul_pos hR hp)
            (mul_le_mul_of_nonneg_right (by linarith) hp.le)
        rw [max_eq_right hk] at ih
        rw [max_eq_right (show N ≤ k+1 by omega),Nat.cast_succ]
        have h : w k = (1/((k : ℝ)+1))^2 := if_pos hk
        linarith
      · have hk' : k+1 ≤ N := by omega
        rw [max_eq_left hk',show w k = 0 from if_neg hk,add_zero]
        rwa [max_eq_left (show k≤N by omega)] at ih
  change (∑ i : Fin m, w i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  exact (hsum m).trans (sub_le_self _ (by positivity))

private theorem criticalInterfaceHilbert_power_entry {m n p : ℕ} (hp : 2 ≤ p)
    (i : Fin m) (j : Fin n) :
    (criticalInterfaceHilbert m n i j)^(2*p) ≤
      (1/Real.pi)^(2*p)*((1/((i.val : ℝ)+1))^2 * (1/((j.val : ℝ)+1))^2) := by
  let a : ℝ := (i.val : ℝ)+j.val+1
  let u : ℝ := i.val+1
  let v : ℝ := j.val+1
  have hu : 1 ≤ u := by unfold u; linarith [show 0 ≤ (i.val : ℝ) by positivity]
  have hv : 1 ≤ v := by unfold v; linarith [show 0 ≤ (j.val : ℝ) by positivity]
  have ha : 1 ≤ a := by unfold a; linarith
    [show 0 ≤ (i.val : ℝ) by positivity,show 0 ≤ (j.val : ℝ) by positivity]
  have h₁ : u ≤ a := by unfold u a; linarith [show 0 ≤ (j.val : ℝ) by positivity]
  have h₂ : v ≤ a := by unfold v a; linarith [show 0 ≤ (i.val : ℝ) by positivity]
  have hprod : u*v ≤ a^2 := by
    rw [pow_two]
    exact mul_le_mul h₁ h₂ (zero_le_one.trans hv) (zero_le_one.trans ha)
  have hp' : 4 ≤ 2*p := by omega
  have hInv : 1/a ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one ha
  change (1/(Real.pi*a))^(2*p) ≤ (1/Real.pi)^(2*p)*((1/u)^2*(1/v)^2)
  rw [← one_div_mul_one_div,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (1/a)^4 := pow_le_pow_of_le_one (by positivity) hInv hp'
    _ = (1/a^2)^2 := by rw [div_pow,one_pow,div_pow,one_pow,← pow_mul]
    _ ≤ (1/(u*v))^2 := by
      have hUV : 0 < u*v := mul_pos (zero_lt_one.trans_le hu) (zero_lt_one.trans_le hv)
      exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hUV hprod) _
    _ = _ := by rw [← one_div_mul_one_div,mul_pow]

/-- Uniform Frobenius approximation to the inverse-power interface
kernel for every integral power at least two. -/
theorem criticalInterfaceDyadic_power_frobenius {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (hk : 0 < k) (m n : ℕ) :
    let H := criticalInterfaceHilbert m n
    let B := criticalInterfaceDyadic m n k k
    (∑ i, ∑ j, (H i j^p-B i j^p)^2) ≤
      (((p : ℝ)*2^p*(1/2 : ℝ)^k)^2*(Real.pi^2/6)^2 +
        (2*(1/2 : ℝ)^k)*(Real.pi^2/6))*(1/Real.pi)^(2*p) := by
  classical
  dsimp only
  let H := criticalInterfaceHilbert m n
  let B := criticalInterfaceDyadic m n k k
  let E := ((p : ℝ)*2^p*(1/2 : ℝ)^k)^2
  let P := (1/Real.pi)^(2*p)
  let w (i : ℕ) := (1/((i : ℝ)+1))^2
  let N := 2^k-1
  have hN : 0 < N := by
    unfold N
    have h := Nat.one_lt_pow (ne_of_gt hk) (by decide : 1 < 2)
    omega
  have hcut (i : Fin m) : ¬criticalInterfaceDyadicBlock i < k → N ≤ i.val := by
    intro hi
    have h := (Nat.pow_le_iff_le_log (by decide : 1<2) (by omega : i.val+1 ≠ 0)).mpr (le_of_not_gt hi)
    unfold N
    omega
  have hlocal (i : Fin m) (j : Fin n) :
      (H i j^p-B i j^p)^2 ≤
        E*(P*(w i.val*w j.val)) +
          (if N ≤ i.val then P*(w i.val*w j.val) else 0) := by
    have hH : 0 ≤ H i j := by simp only [H,criticalInterfaceHilbert,Matrix.of_apply]; positivity
    have hP := criticalInterfaceHilbert_power_entry hp i j
    have hP' : (H i j^p)^2 ≤ P*(w i.val*w j.val) := by
      rw [← pow_mul,mul_comm p]
      exact hP
    by_cases hi : criticalInterfaceDyadicBlock i < k
    · have herr := criticalInterfaceDyadic_entry (d := k) i j hi
      have hB : |B i j| ≤ 2*H i j := by
        have hh : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc
          _ = |H i j -(H i j-B i j)| := by congr 1; ring
          _ ≤ |H i j|+|H i j-B i j| := abs_sub _ _
          _ ≤ H i j + (1/2 : ℝ)^k*H i j := by rw [abs_of_nonneg hH]; exact add_le_add_left herr _
          _ ≤ _ := by nlinarith
      have hh := critical_pow_error hH hB herr p
      have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs,mul_pow] at hh'
      exact (hh'.trans (mul_le_mul_of_nonneg_left hP' (sq_nonneg _))).trans
        (le_add_of_nonneg_right (ite_nonneg (by positivity) le_rfl))
    · rw [show B i j = 0 from criticalInterfaceDyadic_zero i j (le_of_not_gt hi),
        zero_pow (by omega : p ≠ 0),sub_zero,if_pos (hcut i hi)]
      exact hP'.trans (le_add_of_nonneg_left (by positivity))
  have hWm : (∑ i : Fin m, w i.val) ≤ Real.pi^2/6 := criticalHilbertCell_rankOne_weight_sq m
  have hWn : (∑ j : Fin n, w j.val) ≤ Real.pi^2/6 := criticalHilbertCell_rankOne_weight_sq n
  have hWtail : (∑ i : Fin m, if N ≤ i.val then w i.val else 0) ≤ 2*(1/2 : ℝ)^k := by
    refine (critical_interface_inverse_square_tail hN m).trans ?_
    have htwo : 2 ≤ 2^k := Nat.one_lt_pow hk.ne' (by decide : 1 < 2)
    have h2R : (2 : ℝ) ≤ 2^k := by exact_mod_cast htwo
    have hNR : (N : ℝ) = (2 : ℝ)^k-1 := by simp [N,Nat.cast_sub (by omega : 1≤2^k)]
    rw [hNR,div_pow,one_pow,← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    linarith
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, (E*(P*(w i.val*w j.val)) +
        (if N ≤ i.val then P*(w i.val*w j.val) else 0)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hlocal i j
    _ = (E*(∑ i : Fin m,w i.val)*(∑ j : Fin n,w j.val) +
        (∑ i : Fin m, if N ≤ i.val then w i.val else 0)*(∑ j : Fin n,w j.val))*P := by
      simp_rw [Finset.sum_add_distrib,show ∀ i : Fin m, ∀ j : Fin n,
        (if N ≤ i.val then P*(w i.val*w j.val) else 0) =
          P*((if N ≤ i.val then w i.val else 0)*w j.val) by
            intro i j; split <;> simp_all]
      simp_rw [← Finset.mul_sum,← Finset.sum_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [pow_two (Real.pi^2/6),mul_assoc E]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (mul_le_mul hWm hWn
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (sq_nonneg _)
      · exact mul_le_mul hWtail hWn (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end CornerActualScan
end IsingInAField
