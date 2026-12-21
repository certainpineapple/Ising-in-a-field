import IsingInAField.CriticalSingularRankApproximation
import Mathlib.Algebra.Order.Floor.Semiring

open Matrix

namespace IsingInAField
namespace CornerActualScan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A power threshold achieved at linear rank gives inverse-power
growth of the threshold count. -/
theorem criticalSingularHigh_power_rank_to_power (A : Matrix ι κ ℝ)
    {C : ℝ} (hC : 0 ≤ C) {p d : ℕ} (hp : 0 < p)
    (h : ∀ q : ℕ, 0 < q → (criticalSingularHigh A (C/(q : ℝ)^p)).card ≤ d*q)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ((criticalSingularHigh A t).card : ℝ) ≤
      d*((max 1 C)^(1/(p : ℝ))+2)*t^(-(1/(p : ℝ))) := by
  let D := max 1 C
  let e := 1/(p : ℝ)
  let x := (D/t)^e
  let q := ⌈x⌉₊+1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left 1 C)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have he : 0 < e := by unfold e; positivity
  have hx : 0 < x := by unfold x; positivity
  have hq : 0 < q := by unfold q; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqx : x ≤ (q : ℝ) := (Nat.le_ceil x).trans (by unfold q; push_cast; linarith)
  have hq' : (q : ℝ) < x+2 := by
    unfold q
    push_cast
    linarith [Nat.ceil_lt_add_one hx.le]
  have hxP : x^p = D/t := by
    unfold x
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),
      show e*(p : ℝ)=1 by unfold e; field_simp,Real.rpow_one]
  have hgate : C/(q : ℝ)^p ≤ t := by
    have h := pow_le_pow_left₀ hx.le hqx p
    rw [hxP] at h
    apply (div_le_iff₀ (pow_pos hqR p)).mpr
    exact (le_max_right 1 C).trans (by rwa [div_le_iff₀ ht, mul_comm] at h)
  have hcount : ((criticalSingularHigh A t).card : ℝ) ≤ (d : ℝ)*q := by
    exact_mod_cast ((Finset.card_le_card (show criticalSingularHigh A t ⊆
      criticalSingularHigh A (C/(q : ℝ)^p) from fun i hi =>
        (criticalSingularHigh_mem _ _ _).mpr
          (hgate.trans_lt ((criticalSingularHigh_mem _ _ _).mp hi)))).trans (h q hq))
  have hη : 1 ≤ t^(-e) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (neg_nonpos.mpr he.le)
  have hq'' : (q : ℝ) ≤ (D^e+2)*t^(-e) := by
    apply hq'.le.trans
    have hX : x = D^e*t^(-e) := by
      unfold x
      rw [Real.div_rpow hD.le ht.le,Real.rpow_neg ht.le,div_eq_mul_inv]
    rw [hX,add_mul]
    linarith
  calc
    _ ≤ (d : ℝ)*(q : ℝ) := hcount
    _ ≤ (d : ℝ)*((D^e+2)*t^(-e)) := mul_le_mul_of_nonneg_left hq'' (by positivity)
    _ = _ := by ring

end CornerActualScan
end IsingInAField
