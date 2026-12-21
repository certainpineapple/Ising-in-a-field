import IsingInAField.SquareLattice
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic

namespace IsingInAField

/-- Integer translations that place a coordinate interval `[lo, hi]` inside
the side-`L` interval `[0,L)`. -/
def coordinateTranslations (L lo hi : ℤ) : Finset ℤ :=
  Finset.Icc (-lo) (L - 1 - hi)

/-- The interval-bound characterization underlying the rectangle count: every
coordinate in `[lo,hi]` lands in `[0,L)` exactly for the translations in the
finite interval used above. -/
theorem intervalTranslate_iff (L lo hi t : ℤ) (hlo : lo ≤ hi) :
    (∀ x : ℤ, lo ≤ x → x ≤ hi → 0 ≤ x + t ∧ x + t < L) ↔
      -lo ≤ t ∧ t ≤ L - 1 - hi := by
  constructor
  · intro h
    have hlow := h lo le_rfl hlo
    have hhigh := h hi hlo le_rfl
    constructor <;> omega
  · rintro ⟨htlo, hthi⟩ x hxl hxh
    constructor <;> omega

/-- The exact one-dimensional boundary count. The span is `hi - lo`, so the
number of placements is the positive part of `L - span`. -/
theorem coordinateTranslations_card (L lo hi : ℤ) :
    (coordinateTranslations L lo hi).card = Int.toNat (max 0 (L - (hi - lo))) := by
  rw [coordinateTranslations, Int.card_Icc]
  have h : L - 1 - hi + 1 - (-lo) = L - (hi - lo) := by omega
  rw [h]
  by_cases hn : 0 ≤ L - (hi - lo)
  · rw [max_eq_right hn]
  · have hp : L - (hi - lo) < 0 := lt_of_not_ge hn
    rw [max_eq_left (le_of_lt hp)]
    exact Int.toNat_of_nonpos (le_of_lt hp)

/-- Product formula for the translations of an axis-aligned support rectangle.
The two coordinate choices are independent. -/
theorem squareRectangleTranslateCount (L xlo xhi ylo yhi : ℤ) :
    ((coordinateTranslations L xlo xhi) ×ˢ
      (coordinateTranslations L ylo yhi)).card =
      Int.toNat (max 0 (L - (xhi - xlo))) *
        Int.toNat (max 0 (L - (yhi - ylo))) := by
  rw [Finset.card_product, coordinateTranslations_card, coordinateTranslations_card]

private theorem supportCoordinateTranslate_iff {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (f : α → ℤ) (L t : ℤ) :
    (∀ p ∈ s, 0 ≤ f p + t ∧ f p + t < L) ↔
      t ∈ coordinateTranslations L ((s.image f).min' (hs.image f))
        ((s.image f).max' (hs.image f)) := by
  rw [coordinateTranslations, Finset.mem_Icc]
  constructor
  · intro h
    obtain ⟨p, hp, hpmin⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image f) (hs.image f))
    obtain ⟨q, hq, hqmax⟩ := Finset.mem_image.mp (Finset.max'_mem (s.image f) (hs.image f))
    have hl := (h p hp).1
    have hu := (h q hq).2
    constructor <;> omega
  · rintro ⟨hl, hu⟩ p hp
    have hmin := Finset.min'_le (s.image f) (f p) (Finset.mem_image_of_mem f hp)
    have hmax := Finset.le_max' (s.image f) (f p) (Finset.mem_image_of_mem f hp)
    constructor <;> omega

/-- The finite set of translations placing a nonempty support in the side-`L` box. -/
def squareSupportTranslations (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (L : ℤ) : Finset (ℤ × ℤ) :=
  (coordinateTranslations L ((s.image Prod.fst).min' (hs.image Prod.fst))
    ((s.image Prod.fst).max' (hs.image Prod.fst))) ×ˢ
  (coordinateTranslations L ((s.image Prod.snd).min' (hs.image Prod.snd))
    ((s.image Prod.snd).max' (hs.image Prod.snd)))

theorem mem_squareSupportTranslations_iff (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (L : ℤ) (t : ℤ × ℤ) :
    t ∈ squareSupportTranslations s hs L ↔
      ∀ p ∈ s, (0 ≤ p.1 + t.1 ∧ p.1 + t.1 < L) ∧
        (0 ≤ p.2 + t.2 ∧ p.2 + t.2 < L) := by
  rw [squareSupportTranslations, Finset.mem_product,
    ← supportCoordinateTranslate_iff s hs Prod.fst L t.1, ← supportCoordinateTranslate_iff s hs Prod.snd L t.2]
  constructor
  · rintro ⟨hx, hy⟩ p hp
    exact ⟨hx p hp, hy p hp⟩
  · exact fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩

/-- The coordinate span of a finite nonempty support under a coordinate projection. -/
def supportCoordinateSpan {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℤ) : ℤ :=
  (s.image f).max' (hs.image f) - (s.image f).min' (hs.image f)

/-- The exact count of translations of the original support into the box. -/
theorem squareSupportTranslations_card (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (L : ℤ) :
    (squareSupportTranslations s hs L).card =
      Int.toNat (max 0 (L - supportCoordinateSpan s hs Prod.fst)) *
      Int.toNat (max 0 (L - supportCoordinateSpan s hs Prod.snd)) := by
  exact squareRectangleTranslateCount L _ _ _ _

open Filter Topology in
/-- For a fixed nonempty support, the proportion of translations available
relative to the square volume tends to one. -/
theorem squareSupportTranslations_normalized_tendsto_one
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) :
    Tendsto (fun L : ℕ => ((squareSupportTranslations s hs L).card : ℝ) / (L : ℝ)^2)
      atTop (𝓝 1) := by
  let dx := supportCoordinateSpan s hs Prod.fst
  let dy := supportCoordinateSpan s hs Prod.snd
  have hx : Tendsto (fun L : ℕ => 1 - (dx : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_div_atTop_nhds_zero_nat (dx : ℝ)).const_sub 1
  have hy : Tendsto (fun L : ℕ => 1 - (dy : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_div_atTop_nhds_zero_nat (dy : ℝ)).const_sub 1
  have hprod := hx.mul hy
  rw [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop (max 1 (max dx.toNat dy.toNat))] with L hL
  have hLpos : 0 < L := lt_of_lt_of_le (by decide : 0 < 1) ((le_max_left _ _).trans hL)
  have hreal : (L : ℝ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hd (d : ℤ) (hd : d.toNat ≤ L) :
      ((Int.toNat (max 0 ((L : ℤ) - d)) : ℕ) : ℝ) = (L : ℝ) - (d : ℝ) := by
    have hle : d ≤ (L : ℤ) := by omega
    rw [max_eq_right (sub_nonneg.mpr hle), ← Int.cast_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr hle), Int.cast_sub, Int.cast_natCast]
  have hdx := hd dx ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hdy := hd dy ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  rw [squareSupportTranslations_card, Nat.cast_mul]
  change _ = ((Int.toNat (max 0 ((L : ℤ) - dx)) : ℝ) *
    (Int.toNat (max 0 ((L : ℤ) - dy)) : ℝ)) / (L : ℝ)^2
  rw [hdx, hdy]
  have hfactor (d : ℝ) : 1 - d / (L : ℝ) = ((L : ℝ) - d) / (L : ℝ) := by
    rw [sub_div, div_self hreal]
  rw [hfactor, hfactor, div_mul_div_comm, pow_two]

theorem supportCoordinateSpan_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℤ) : 0 ≤ supportCoordinateSpan s hs f :=
  sub_nonneg.mpr (Finset.le_max' _ _ (Finset.min'_mem _ (hs.image f)))

/-- The finite-volume correction is at most the sum of the coordinate spans
times the side length once the box is at least as wide as both spans. -/
theorem squareSupportTranslations_card_error_bound
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (L : ℤ)
    (hx : supportCoordinateSpan s hs Prod.fst ≤ L)
    (hy : supportCoordinateSpan s hs Prod.snd ≤ L) :
    |((squareSupportTranslations s hs L).card : ℝ) - (L : ℝ)^2| ≤
      ((supportCoordinateSpan s hs Prod.fst : ℝ) +
        (supportCoordinateSpan s hs Prod.snd : ℝ)) * (L : ℝ) := by
  let a := supportCoordinateSpan s hs Prod.fst
  let b := supportCoordinateSpan s hs Prod.snd
  have ha : 0 ≤ (a : ℝ) := by exact_mod_cast supportCoordinateSpan_nonneg s hs Prod.fst
  have hb : 0 ≤ (b : ℝ) := by exact_mod_cast supportCoordinateSpan_nonneg s hs Prod.snd
  have hbr : (b : ℝ) ≤ (L : ℝ) := by exact_mod_cast hy
  have hL : 0 ≤ (L : ℝ) := hb.trans hbr
  have hcast (d : ℤ) (hd : d ≤ L) :
      (Int.toNat (max 0 (L - d)) : ℝ) = (L : ℝ) - (d : ℝ) := by
    rw [max_eq_right (sub_nonneg.mpr hd), ← Int.cast_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr hd), Int.cast_sub]
  rw [squareSupportTranslations_card, Nat.cast_mul, hcast _ hx, hcast _ hy]
  change |((L : ℝ) - (a : ℝ)) * ((L : ℝ) - (b : ℝ)) - (L : ℝ)^2| ≤
    ((a : ℝ) + (b : ℝ)) * (L : ℝ)
  have hsign : ((L : ℝ) - (a : ℝ)) * ((L : ℝ) - (b : ℝ)) - (L : ℝ)^2 ≤ 0 := by
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hbr), mul_nonneg hb hL]
  rw [abs_of_nonpos hsign]
  nlinarith only [mul_nonneg ha hb]
end IsingInAField
