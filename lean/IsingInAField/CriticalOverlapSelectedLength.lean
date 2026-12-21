import IsingInAField.CriticalPhysicalOverlapCeiling

open Matrix Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalOverlapSelectedWidth (m : ℕ) (b : ℝ) (D : ℕ) : ℕ :=
  (2*m) * ⌈(D : ℝ)^b / (2*(m : ℝ))⌉₊

/-- Exact least-multiple rule from revised L243, including the strict
one-period overshoot bound. -/
theorem criticalOverlapSelectedWidth_spec {m : ℕ} (hm : 0 < m) (b : ℝ) (D : ℕ) :
    let L := criticalOverlapSelectedWidth m b D
    (2*m) ∣ L ∧ (D : ℝ)^b ≤ (L : ℝ) ∧
      (L : ℝ) < (D : ℝ)^b + 2*(m : ℝ) ∧
      ∀ U : ℕ, (2*m) ∣ U → (D : ℝ)^b ≤ (U : ℝ) → L ≤ U := by
  let x := (D : ℝ)^b
  let p := 2*(m : ℝ)
  have hp : 0 < p := by dsimp [p]; positivity
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  dsimp only [criticalOverlapSelectedWidth]
  refine ⟨dvd_mul_right _ _,?_,?_,?_⟩
  · push_cast
    change x ≤ p * ↑⌈x/p⌉₊
    simpa only [mul_comm p] using (div_le_iff₀ hp).mp (Nat.le_ceil (x/p))
  · push_cast
    change p * ↑⌈x/p⌉₊ < x+p
    calc
      _ < p*(x/p+1) := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_nonneg hx hp.le)) hp
      _ = _ := by field_simp [hp.ne'] <;> ring
  · intro U hU hxU
    obtain ⟨n,rfl⟩ := hU
    apply Nat.mul_le_mul_left
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hp).mpr
    push_cast at hxU
    rw [mul_comm]
    exact hxU

/-- For fixed positive m and b>12 the chosen widths diverge, so the uniform
physical bound applies along the exact length choice (not a diagonal in a
dimension-dependent eventual statement). -/
theorem criticalOverlapSelectedWidth_halfIndex_tendsto {m : ℕ} (hm : 0 < m)
    {b : ℝ} (hb : 12 < b) :
    Tendsto (fun D : ℕ => m * ⌈(D : ℝ)^b / (2*(m : ℝ))⌉₊ - 1) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (2*(n+1))] with D hD
  have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hle : (D : ℝ) ≤ (D : ℝ)^b := calc
    _ = (D : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hDr (by linarith)
  have hwidth := (criticalOverlapSelectedWidth_spec hm b D).2.1
  have hDn : D ≤ criticalOverlapSelectedWidth m b D := by exact_mod_cast hle.trans hwidth
  dsimp [criticalOverlapSelectedWidth] at hDn
  rw [Nat.mul_assoc] at hDn
  omega

/-- The manuscript's conditional overlap at its selected alternating length. -/
theorem criticalOverlap_atSelectedWidth_eventually {m : ℕ} (hm : 0 < m)
    {b : ℝ} (hb : 12 < b) :
    ∀ᶠ D : ℕ in atTop,
      ∀ (hD : 3 ≤ D),
      letI : NeZero D := ⟨by omega⟩
      let k := m * ⌈(D : ℝ)^b / (2*(m : ℝ))⌉₊ - 1
      let L := 2*(k+1)
      let q := Real.exp (-2*criticalSquareCoupling)
      let F := criticalTrialFD D q
      let δ := criticalBulkSpectralPressure - Real.log F
      let Λ := criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos
      L = criticalOverlapSelectedWidth m b D ∧
      ∃ A : Bool → Matrix (Fin D) (Fin D) ℂ,
        criticalTrialE_singularNorm A=1 ∧ criticalLargestSingular (criticalTrialB q A)=F ∧
        ∃ w : Bits L → ℂ,
          (∑ i, star (w i)*w i=1) ∧
          (criticalComplexPhysicalTransfer L).mulVec w=(Λ : ℂ) • w ∧
          (δ ≤ Real.pi/(48*(L : ℝ)^2) →
            ((D : ℝ)^11)⁻¹ ≤
              Complex.normSq (∑ i, star (w i)*criticalAlternatingTrial A (k+1) i)) := by
  filter_upwards [(criticalOverlapSelectedWidth_halfIndex_tendsto hm hb).eventually
    criticalPhysical_ceiling_overlap_uniform] with D H
  intro hD
  dsimp only at H ⊢
  refine ⟨?_,H D hD⟩
  let c := ⌈(D : ℝ)^b / (2*(m : ℝ))⌉₊
  have hcp : 0 < c := by
    have hd : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hd' : 0 < (D : ℝ)^b / (2*(m : ℝ)) := by positivity
    by_contra! hc
    have hz : c = 0 := by omega
    have hc' := Nat.le_ceil ((D : ℝ)^b / (2*(m : ℝ)))
    change _ ≤ (c : ℝ) at hc'
    rw [hz,Nat.cast_zero] at hc'
    exact (not_le_of_gt hd') hc'
  change 2*(m*c-1+1) = (2*m)*c
  rw [Nat.sub_add_cancel (show 1 ≤ m*c by exact Nat.succ_le_of_lt (Nat.mul_pos hm hcp)),
    Nat.mul_assoc]

end CornerActualScan
end IsingInAField
