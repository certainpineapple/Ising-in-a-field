import IsingInAField.TranslationClassCoeffLimit
import IsingInAField.SquareUniformLogBound
import IsingInAField.LogSeriesLimit

open Filter Topology

namespace IsingInAField

theorem squareBox_card_nat (L : ℕ) : (squareBox L).card = L ^ 2 := by
  rw [squareBox, Finset.card_product, Int.card_Icc, show (L : ℤ) - 1 + 1 - 0 = L by omega]
  simp [pow_two]

@[simp] theorem squareAnchoredLogCoeff_zero (q : ℂ) : squareAnchoredLogCoeff q 0 = 0 := by
  have he : anchoredDegreeMonomials 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨hdeg, _, hnon, _⟩ := mem_anchoredDegreeMonomials.mp hd
    have hz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hdeg
    subst d
    simp at hnon
  simp [squareAnchoredLogCoeff, he]

/-- Per-site coefficients of the ordinary formal log of the plus-box polynomial,
with the zero side length assigned the value zero by division. -/
noncomputable def squarePlusLogCoeff (K : ℝ) (L n : ℕ) : ℂ :=
  PowerSeries.coeff ℂ n
    (formalLog (squareUniformActivitySeries (squareBox L) (Real.exp (-2 * K) : ℂ))) /
    (L : ℂ) ^ 2

@[simp] theorem squarePlusLogCoeff_zero_index (K : ℝ) (L : ℕ) :
    squarePlusLogCoeff K L 0 = 0 := by
  simp [squarePlusLogCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff]

theorem tendsto_squarePlusLogCoeff (K : ℝ) (n : ℕ) :
    Tendsto (fun L : ℕ => squarePlusLogCoeff K L n) atTop
      (𝓝 (squareAnchoredLogCoeff (Real.exp (-2 * K) : ℂ) n)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact tendsto_coeff_squareUniformActivityLog_squareBox (Real.exp (-2 * K) : ℂ) n hn

theorem norm_squarePlusLogCoeff_le (K : ℝ) (hK : 0 ≤ K) (L n : ℕ) (hn : 0 < n) :
    ‖squarePlusLogCoeff K L n‖ ≤ 1 / (n : ℝ) := by
  rcases L.eq_zero_or_pos with rfl | hL
  · simp [squarePlusLogCoeff]
  · have hbox : (squareBox L).Nonempty := Finset.card_pos.mp (by
      rw [squareBox_card_nat]
      positivity)
    have h := norm_coeff_squareUniformActivityLog_per_site_le (squareBox L) hbox K hK n hn
    simpa only [squarePlusLogCoeff, squareBox_card_nat, Nat.cast_pow] using h

/-- The limiting coefficients inherit the finite-volume 1/n estimate. -/
theorem norm_squareAnchoredLogCoeff_le (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 0 < n) :
    ‖squareAnchoredLogCoeff (Real.exp (-2 * K) : ℂ) n‖ ≤ 1 / (n : ℝ) :=
  le_of_tendsto (tendsto_norm.comp (tendsto_squarePlusLogCoeff K n))
    (Eventually.of_forall fun L => norm_squarePlusLogCoeff_le K hK L n hn)

/-- The series formed by the finite plus-box log coefficients is absolutely
summable and converges uniformly to the anchored log series on each closed
subdisk of the unit disk. -/
theorem squarePlusLogSeries_limit
    (K : ℝ) (hK : 0 ≤ K) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (∀ x : ℂ, ‖x‖ ≤ r →
      (∀ L, Summable (fun n : ℕ => ‖squarePlusLogCoeff K L n * x ^ n‖)) ∧
      Summable (fun n : ℕ => ‖squareAnchoredLogCoeff (Real.exp (-2 * K) : ℂ) n * x ^ n‖)) ∧
    TendstoUniformlyOn
      (fun L x => ∑' n : ℕ, squarePlusLogCoeff K L n * x ^ n)
      (fun x => ∑' n : ℕ, squareAnchoredLogCoeff (Real.exp (-2 * K) : ℂ) n * x ^ n)
      atTop (Metric.closedBall (0 : ℂ) r) :=
  logSeriesLimit_of_coeff_tendsto (tendsto_squarePlusLogCoeff K)
    (squarePlusLogCoeff_zero_index K) (norm_squarePlusLogCoeff_le K hK) hr hr1

end IsingInAField
