import IsingInAField.SquareRepresentativeNormalization
import IsingInAField.SquareTranslateCount

open scoped BigOperators

namespace IsingInAField

/-- The square box with integer coordinates in the half-open interval `[0,L)`. -/
def squareBox (L : ℤ) : Finset LatticeVertex :=
  Finset.Icc 0 (L - 1) ×ˢ Finset.Icc 0 (L - 1)

theorem mem_squareBox_iff (L : ℤ) (v : LatticeVertex) :
    v ∈ squareBox L ↔ (0 ≤ v.1 ∧ v.1 < L) ∧ (0 ≤ v.2 ∧ v.2 < L) := by
  simp only [squareBox, Finset.mem_product, Finset.mem_Icc]
  omega

theorem squareMultiIndexTranslate_support_subset_box_iff
    (d : LatticeVertex →₀ ℕ) (hd : d.support.Nonempty)
    (L : ℤ) (t : LatticeVertex) :
    (squareMultiIndexTranslate t d).support ⊆ squareBox L ↔
      t ∈ squareSupportTranslations d.support hd L := by
  rw [support_squareMultiIndexTranslate, mem_squareSupportTranslations_iff]
  constructor
  · intro h v hv
    exact (mem_squareBox_iff L (squareTranslate t v)).mp
      (h (Finset.mem_image_of_mem _ hv))
  · intro h v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_squareBox_iff L (squareTranslate t w)).mpr (h w hw)

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient attached to a fixed multiplicity vector is computed in its
support alone, independently of the ambient region. -/
noncomputable def squareSupportLogCoeff (q : K) (d : LatticeVertex →₀ ℕ) : K :=
  MvPowerSeries.coeff K d (squareActivityLogSeries d.support q)

/-- Once the translated support is inside the region, its log coefficient is
the fixed coefficient of the original multiplicity vector. -/
theorem coeff_squareActivityLog_translate_eq_support
    (q : K) (d : LatticeVertex →₀ ℕ) (t : LatticeVertex) (U : Finset LatticeVertex)
    (h : (squareMultiIndexTranslate t d).support ⊆ U) :
    MvPowerSeries.coeff K (squareMultiIndexTranslate t d) (squareActivityLogSeries U q) =
      squareSupportLogCoeff q d := by
  rw [coeff_squareActivityLog_eq_restrict h q _ (Finset.Subset.refl _),
    support_squareMultiIndexTranslate]
  exact coeff_squareActivityLog_translate t d.support q d

/-- The contribution of a fixed representative is its box-independent
coefficient times the number of its legal translations. -/
theorem sum_squareSupportTranslations_logCoeff
    (q : K) (d : LatticeVertex →₀ ℕ) (hd : d.support.Nonempty) (L : ℤ) :
    (∑ t ∈ squareSupportTranslations d.support hd L,
      MvPowerSeries.coeff K (squareMultiIndexTranslate t d)
        (squareActivityLogSeries (squareBox L) q)) =
      ((squareSupportTranslations d.support hd L).card : K) * squareSupportLogCoeff q d := by
  calc
    _ = ∑ _ ∈ squareSupportTranslations d.support hd L, squareSupportLogCoeff q d := by
      apply Finset.sum_congr rfl
      intro t ht
      exact coeff_squareActivityLog_translate_eq_support q d t (squareBox L)
        ((squareMultiIndexTranslate_support_subset_box_iff d hd L t).mpr ht)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The same contribution expressed with the two exact coordinate counts. -/
theorem sum_squareSupportTranslations_logCoeff_eq_span_product
    (q : K) (d : LatticeVertex →₀ ℕ) (hd : d.support.Nonempty) (L : ℤ) :
    (∑ t ∈ squareSupportTranslations d.support hd L,
      MvPowerSeries.coeff K (squareMultiIndexTranslate t d)
        (squareActivityLogSeries (squareBox L) q)) =
      (↑(Int.toNat (max 0 (L - supportCoordinateSpan d.support hd Prod.fst)) *
        Int.toNat (max 0 (L - supportCoordinateSpan d.support hd Prod.snd))) : K) *
        squareSupportLogCoeff q d := by
  rw [sum_squareSupportTranslations_logCoeff, squareSupportTranslations_card]

end IsingInAField
