import IsingInAField.CornerCutGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators

namespace IsingInAField

/-- A common refinement of all the consecutive layer grids used by a
finite corner. -/
def cornerGlobalGridSize (N : ℕ) : ℕ := ∏ i ∈ Finset.range N, cornerCutGridSize i

theorem cornerGlobalGridSize_pos (N : ℕ) : 0 < cornerGlobalGridSize N := by
  unfold cornerGlobalGridSize
  have h : ∀ s : Finset ℕ, 0 < ∏ i ∈ s, cornerCutGridSize i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact Nat.mul_pos (by unfold cornerCutGridSize cornerLayerWidth; positivity) ih
  exact h _

private theorem pairGrid_dvd_global {N i : ℕ} (hi : i < N) :
    cornerCutGridSize i ∣ cornerGlobalGridSize N :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)

private theorem layerWidth_dvd_global {N i : ℕ} (hi : i < N) :
    cornerLayerWidth i ∣ cornerGlobalGridSize N :=
  dvd_trans (dvd_mul_right _ _) (pairGrid_dvd_global hi)

private def globalGridLabel (N j i : ℕ) : ℕ :=
  j / (cornerGlobalGridSize N / cornerLayerWidth i)

/-- A common-grid cut, extended past the last relevant layer by increasing
the label by one at each successive layer. -/
def cornerGlobalCut (N j i : ℕ) : ℕ :=
  if i < N then globalGridLabel N j i else globalGridLabel N j (N-1) + (i-(N-1))

private theorem globalGridLayer_fiber {N i a : ℕ} (hi : i < N) (ha : a < cornerLayerWidth i) :
    ((Finset.range (cornerGlobalGridSize N)).filter fun j => globalGridLabel N j i = a).card =
      cornerGlobalGridSize N / cornerLayerWidth i := by
  obtain ⟨d,hd⟩ := layerWidth_dvd_global hi
  have hw : 0 < cornerLayerWidth i := by unfold cornerLayerWidth; omega
  have hd₀ : 0 < d := by
    have hp := cornerGlobalGridSize_pos N
    by_contra! h
    have hh : d = 0 := by omega
    simp [hd, hh] at hp
  have hquot : cornerGlobalGridSize N / cornerLayerWidth i = d := by
    rw [hd, Nat.mul_div_cancel_left _ hw]
  unfold globalGridLabel
  rw [hquot, hd]
  have he : ((Finset.range (cornerLayerWidth i*d)).filter fun j => j / d = a) =
      Finset.Ico (a*d) ((a+1)*d) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have hb : (a+1)*d ≤ cornerLayerWidth i*d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt ha)
    constructor
    · rintro ⟨_,heq⟩
      exact ⟨(Nat.le_div_iff_mul_le hd₀).mp (by omega),
        (Nat.div_lt_iff_lt_mul hd₀).mp (by omega)⟩
    · rintro ⟨hlo,hhi⟩
      have hl := (Nat.le_div_iff_mul_le hd₀).mpr hlo
      have hh := (Nat.div_lt_iff_lt_mul hd₀).mpr hhi
      exact ⟨hhi.trans_le hb, by omega⟩
  rw [he, Nat.card_Ico, Nat.add_mul, Nat.one_mul]
  omega

/-- The global cut has the exact uniform marginal at every layer of the
finite corner. -/
theorem cornerGlobalCut_fiber {N i a : ℕ} (hi : i < N) (ha : a < cornerLayerWidth i) :
    ((Finset.range (cornerGlobalGridSize N)).filter fun j => cornerGlobalCut N j i = a).card =
      cornerGlobalGridSize N / cornerLayerWidth i := by
  simpa only [cornerGlobalCut, if_pos hi] using globalGridLayer_fiber hi ha

private theorem globalGridLabel_lt {N i j : ℕ} (hi : i < N) (hj : j < cornerGlobalGridSize N) :
    globalGridLabel N j i < cornerLayerWidth i := by
  obtain ⟨d,hd⟩ := layerWidth_dvd_global hi
  have hw : 0 < cornerLayerWidth i := by unfold cornerLayerWidth; omega
  have hd₀ : 0 < d := by
    have hp := cornerGlobalGridSize_pos N
    by_contra! h
    have hh : d = 0 := by omega
    simp [hd, hh] at hp
  unfold globalGridLabel
  rw [hd, Nat.mul_div_cancel_left _ hw]
  exact (Nat.div_lt_iff_lt_mul hd₀).mpr (hd ▸ hj)

private theorem globalGrid_pair_refines {N i d j : ℕ}
    (hd : cornerGlobalGridSize N = cornerCutGridSize i * d) :
    (globalGridLabel N j i, globalGridLabel N j (i+1)) = cornerCutGridPair i (j/d) := by
  have hw : 0 < cornerLayerWidth i := by unfold cornerLayerWidth; omega
  have hw' : 0 < cornerLayerWidth (i+1) := by unfold cornerLayerWidth; omega
  apply Prod.ext
  · change j / (cornerGlobalGridSize N / cornerLayerWidth i) =
      j / d / cornerLayerWidth (i+1)
    rw [hd, cornerCutGridSize, Nat.mul_assoc, Nat.mul_div_cancel_left _ hw,
      Nat.div_div_eq_div_mul, Nat.mul_comm d]
  · change j / (cornerGlobalGridSize N / cornerLayerWidth (i+1)) = j / d / cornerLayerWidth i
    rw [hd, cornerCutGridSize, Nat.mul_comm (cornerLayerWidth i), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ hw', Nat.div_div_eq_div_mul, Nat.mul_comm d]

theorem cornerGlobalCut_isCornerCut {N j : ℕ} (hN : 0 < N) (hj : j < cornerGlobalGridSize N) :
    IsCornerCut (cornerGlobalCut N j) := by
  have hlast := globalGridLabel_lt (i := N-1) (by omega : N-1 < N) hj
  constructor
  · intro i
    by_cases hi : i < N
    · simpa [cornerGlobalCut, hi] using globalGridLabel_lt hi hj
    · simp only [cornerGlobalCut, hi, if_false]
      unfold cornerLayerWidth at hlast ⊢
      omega
  · intro i
    by_cases hi : i+1 < N
    · have hi' : i < N := by omega
      obtain ⟨d,hd⟩ := pairGrid_dvd_global hi'
      have hd₀ : 0 < d := by
        have hp := cornerGlobalGridSize_pos N
        by_contra! h
        have hh : d = 0 := by omega
        simp [hd, hh] at hp
      have hk := (Nat.div_lt_iff_lt_mul hd₀).mpr (hd ▸ hj)
      have h := cornerCutGrid_pair_constraints i (j/d) hk
      have he := globalGrid_pair_refines (j := j) hd
      rw [← he] at h
      simpa only [cornerGlobalCut, if_pos hi, if_pos hi'] using h.2.2
    · by_cases hi' : i < N
      · have hEq : i = N-1 := by omega
        subst i
        simp only [cornerGlobalCut, if_pos (by omega : N-1 < N), if_neg hi]
        omega
      · simp only [cornerGlobalCut, if_neg hi', if_neg hi]
        omega

/-- Every positive consecutive transition in the original grid is realized
by some cut of the global grid on the finite corner. -/
theorem exists_cornerGlobalCut_pair {N i r : ℕ} (hi : i+1 < N)
    (hr : r < cornerCutGridSize i) :
    ∃ j < cornerGlobalGridSize N, (cornerGlobalCut N j i, cornerGlobalCut N j (i+1)) =
      cornerCutGridPair i r := by
  obtain ⟨d,hd⟩ := pairGrid_dvd_global (show i < N by omega)
  have hd₀ : 0 < d := by
    have hp := cornerGlobalGridSize_pos N
    by_contra! h
    have hh : d = 0 := by omega
    simp [hd, hh] at hp
  refine ⟨r*d, hd.symm ▸ Nat.mul_lt_mul_of_pos_right hr hd₀, ?_⟩
  simp only [cornerGlobalCut, if_pos hi, if_pos (show i < N by omega)]
  rw [globalGrid_pair_refines hd, Nat.mul_div_cancel _ hd₀]

end IsingInAField
