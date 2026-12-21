import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Data.Finset.BooleanAlgebra

open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Revised E23 L292–297 scalar inequality for discarded Schmidt mass:
any top set of size D with ties admitted gives the same Rényi tail bound. -/
theorem criticalFolding_schmidt_tail_le {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset I) (hs : 0<s.card)
    (horder : ∀ i ∉ s, ∀ j ∈ s, p i ≤ p j) {α : ℝ} (ha : 0<α) (ha' : α<1)
    (hz : 0 < ∑ i, p i ^ α) :
    ∑ i ∈ sᶜ, p i ≤ Real.exp (((1-α)/α) *
      (Real.log (∑ i, p i ^ α)/(1-α)-Real.log (s.card : ℝ))) := by
  let Z := ∑ i, p i^α
  let D : ℝ := s.card
  let u := (1-α)/α
  have hD : 0<D := Nat.cast_pos.mpr hs
  have hu : 0<u := div_pos (sub_pos.mpr ha') ha
  have hsmall (i) (hi : i ∉ s) : p i^α ≤ Z/D := by
    apply (le_div_iff₀ hD).mpr
    calc
      _ = ∑ _j ∈ s, p i^α := by simp [D,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ j ∈ s, p j^α := Finset.sum_le_sum
        (fun j hj => Real.rpow_le_rpow (hp i) (horder i hi j hj) ha.le)
      _ ≤ Z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => Real.rpow_nonneg (hp j) _)
  have htail (i) (hi : i ∈ sᶜ) : p i ≤ (Z/D)^u * p i^α := by
    have hi' := Finset.mem_compl.mp hi
    rcases eq_or_lt_of_le (hp i) with h0 | h0
    · rw [← h0,Real.zero_rpow ha.ne',mul_zero]
    · calc
        p i = p i^(1-α) * p i^α := by rw [← Real.rpow_add h0,sub_add_cancel,Real.rpow_one]
        _ = (p i^α)^u * p i^α := by
          rw [← Real.rpow_mul (hp i),show α*u=1-α by dsimp [u]; field_simp [ha.ne']]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Real.rpow_nonneg (hp i) _) (hsmall i hi') hu.le) (Real.rpow_nonneg (hp i) _)
  calc
    _ ≤ ∑ i ∈ sᶜ, (Z/D)^u * p i^α := Finset.sum_le_sum htail
    _ ≤ (Z/D)^u * Z := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ =>
          Real.rpow_nonneg (hp j) _)) (Real.rpow_nonneg (div_nonneg hz.le hD.le) _)
    _ = _ := by
      rw [Real.rpow_def_of_pos (div_pos hz hD),Real.log_div hz.ne' hD.ne']
      change Real.exp ((Real.log Z-Real.log D)*u) * Z = _
      rw [show Real.exp ((Real.log Z-Real.log D)*u)*Z =
        Real.exp ((Real.log Z-Real.log D)*u)*Real.exp (Real.log Z) from
        congrArg (fun t => Real.exp ((Real.log Z-Real.log D)*u)*t) (Real.exp_log hz).symm]
      rw [← Real.exp_add]
      congr 1
      dsimp only [u,Z,D]
      field_simp [ha.ne',show 1-α≠0 by linarith]
      <;> ring

end CornerActualScan
end IsingInAField
