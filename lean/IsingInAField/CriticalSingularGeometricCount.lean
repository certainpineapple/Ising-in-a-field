import IsingInAField.CriticalSingularRankApproximation
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- A uniform geometric approximation with polynomial rank cost
gives arbitrarily small positive inverse powers in the threshold bound. -/
theorem criticalSingularHigh_geometric_rank_to_power
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) {C q : ℝ} (hC : 1 ≤ C) (hq : 0 < q) (hq₁ : q < 1)
    (D P : ℕ)
    (h : ∀ d : ℕ, (criticalSingularHigh A (C*q^d)).card ≤ D*(d+1)^P)
    {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (ht₁ : t ≤ 1) :
    ((criticalSingularHigh A t).card : ℝ) ≤
      (D : ℝ)*(Real.log C/(-Real.log q)+2 + 1/((η/(P+1))*(-Real.log q)))^P * t^(-η) := by
  classical
  let a := -Real.log q
  let β := η/(P+1)
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq hq₁)
  have hβ : 0 < β := by unfold β; positivity
  have hCt : 1 ≤ C/t := (le_div_iff₀ ht).mpr (by linarith)
  let d := ⌈Real.log (C/t)/a⌉₊
  have hd : Real.log (C/t)/a ≤ (d : ℝ) := Nat.le_ceil _
  have hd' : (d : ℝ) < Real.log (C/t)/a+1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hCt) ha.le)
  have hgate : C*q^d ≤ t := by
    have he : (q : ℝ)^d = Real.exp (-a*(d : ℝ)) := by
      rw [Real.exp_mul,show -a = Real.log q by simp [a],Real.exp_log hq,Real.rpow_natCast]
    have hd₀ := (div_le_iff₀ ha).mp hd
    rw [he]
    have hE : Real.exp (-a*(d : ℝ)) ≤ Real.exp (-(Real.log (C/t))) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ C*Real.exp (-(Real.log (C/t))) := mul_le_mul_of_nonneg_left hE (by linarith)
      _ = t := by
        rw [Real.exp_neg,Real.exp_log (by positivity : 0 < C/t)]
        field_simp
  have hcount : ((criticalSingularHigh A t).card : ℝ) ≤ (D : ℝ)*((d : ℝ)+1)^P := by
    exact_mod_cast ((Finset.card_le_card (show criticalSingularHigh A t ⊆ criticalSingularHigh A (C*q^d)
      from fun i hi => (criticalSingularHigh_mem _ _ _).mpr
        (hgate.trans_lt ((criticalSingularHigh_mem _ _ _).mp hi)))).trans (h d))
  have htβ : 1 ≤ t^(-β) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (neg_nonpos.mpr hβ.le)
  have hlog : -Real.log t ≤ t^(-β)/β := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-β))
    rw [Real.log_rpow ht] at h1
    apply (le_div_iff₀ hβ).mpr
    nlinarith
  let M := Real.log C/a+2+1/(β*a)
  have h0 : 0 ≤ Real.log C/a+2 := add_nonneg (div_nonneg (Real.log_nonneg hC) ha.le) (by norm_num)
  have hM : 0 ≤ M := add_nonneg h0 (by positivity)
  have hmax : (d : ℝ)+1 ≤ M*t^(-β) := by
    rw [Real.log_div (by linarith : 0 < C).ne' ht.ne',sub_div] at hd'
    calc
      _ ≤ Real.log C/a+2+(-Real.log t)/a := by rw [neg_div]; linarith only [hd']
      _ ≤ Real.log C/a+2+(t^(-β)/β)/a :=
        add_le_add_left (div_le_div_of_nonneg_right hlog ha.le) _
      _ ≤ _ := by
        unfold M
        have h := le_mul_of_one_le_right h0 htβ
        calc
          _ = Real.log C/a+2+(1/(β*a))*t^(-β) := by ring
          _ ≤ (Real.log C/a+2)*t^(-β)+(1/(β*a))*t^(-β) := add_le_add_right h _
          _ = _ := by ring
  have hpow : (t^(-β))^P ≤ t^(-η) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
    apply Real.rpow_le_rpow_of_exponent_ge ht ht₁
    have hval : β*(P+1)=η := by unfold β; field_simp
    nlinarith
  refine hcount.trans ?_
  calc
    _ ≤ (D : ℝ)*(M*t^(-β))^P :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax _) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM _))

end CornerActualScan
end IsingInAField
