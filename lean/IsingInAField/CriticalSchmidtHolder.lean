import Mathlib.Analysis.MeanInequalities

open scoped BigOperators

namespace IsingInAField

/-- Finite Hölder bound in the precise Rényi form of the overlap argument.
The finite set can be the leading Schmidt indices, or any set of size at most r. -/
theorem criticalSchmidt_sum_le_renyi {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset ι) (r : ℕ)
    (hr : 0 < r) (hs : s.card ≤ r) {α : ℝ} (hα : 1 < α)
    (hZ : 0 < ∑ i, p i ^ α) :
    (∑ i ∈ s, p i) ≤ Real.exp (((α-1)/α) *
      (Real.log (r : ℝ) - Real.log (∑ i, p i ^ α)/(1-α))) := by
  classical
  let X := ∑ i ∈ s, p i
  let Z := ∑ i, p i ^ α
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => hp i
  have hαp : 0 < α := by linarith
  have hrp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hZs : (∑ i ∈ s, p i ^ α) ≤ Z := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      Real.rpow_nonneg (hp i) _
  have hY : 0 ≤ (r : ℝ) ^ (α-1) * Z := by positivity
  have hpow : X ^ α ≤ (r : ℝ) ^ (α-1) * Z := calc
    _ ≤ (s.card : ℝ) ^ (α-1) * (∑ i ∈ s, p i ^ α) :=
      Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hα.le (fun i _ => hp i)
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) (by linarith))
      hZs (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hp i) _) (by positivity)
  -- Apply the positive reciprocal exponent to the powered inequality.
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hX α) hpow (by positivity : 0 ≤ (1/α : ℝ))
  rw [← Real.rpow_mul hX, show α*(1/α)=1 by field_simp [hαp.ne'], Real.rpow_one] at hh
  apply hh.trans_eq
  change ((r : ℝ) ^ (α-1) * Z) ^ (1/α) = _
  rw [Real.mul_rpow (Real.rpow_nonneg hrp.le _) hZ.le, ← Real.rpow_mul hrp.le,
    Real.rpow_def_of_pos hrp, Real.rpow_def_of_pos hZ, ← Real.exp_add]
  congr 1
  field_simp [hαp.ne', show 1-α ≠ 0 by linarith]
  <;> ring

/-- Weighted form for the diagonal of the projection onto a trial
left Schmidt space, without ordering the eigenvalue list. -/
theorem criticalSchmidt_weighted_le_renyi {ι : Type*} [Fintype ι]
    (p c : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    (r : ℕ) (hr : 0 < r) (hs : ∑ i, c i ≤ (r : ℝ)) {α : ℝ} (hα : 1 < α)
    (hZ : 0 < ∑ i, p i ^ α) :
    (∑ i, c i * p i) ≤ Real.exp (((α-1)/α) *
      (Real.log (r : ℝ) - Real.log (∑ i, p i ^ α)/(1-α))) := by
  classical
  let Z := ∑ i, p i ^ α
  have ha : 0 < α := by linarith
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have he : 1-α⁻¹ = (α-1)/α := by field_simp [ha.ne']
  have he0 : 0 ≤ 1-α⁻¹ := by rw [he]; exact div_nonneg (by linarith) ha.le
  have hW (i) : 0 ≤ c i * p i ^ α := mul_nonneg (hc0 i) (Real.rpow_nonneg (hp i) _)
  have hWZ : (∑ i, c i * p i ^ α) ≤ Z :=
    Finset.sum_le_sum fun i _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc1 i) (Real.rpow_nonneg (hp i) α)
  calc
    _ ≤ (∑ i, c i) ^ (1-α⁻¹) * (∑ i, c i * p i ^ α) ^ α⁻¹ :=
      Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hα.le c p hc0 hp
    _ ≤ (r : ℝ) ^ (1-α⁻¹) * Z ^ α⁻¹ := mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hc0 i) hs he0)
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hW i) hWZ (inv_nonneg.mpr ha.le))
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hW i) _) (by positivity)
    _ = _ := by
      rw [he, Real.rpow_def_of_pos hr', Real.rpow_def_of_pos hZ, ← Real.exp_add]
      congr 1
      field_simp [ha.ne', show 1-α ≠ 0 by linarith]
      <;> ring

end IsingInAField
