import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor.Semiring

namespace IsingInAField

/-- Layer i, counted from zero, contains 2i+1 vertices. -/
def cornerLayerWidth (i : ℕ) : ℕ := 2*i+1

/-- A common denominator for the partitions of [0,1) into the current
and next layer widths. Each grid cell has the same mass. -/
def cornerCutGridSize (i : ℕ) : ℕ :=
  cornerLayerWidth i * cornerLayerWidth (i+1)

/-- The two floor labels of a cell on the common-denominator grid. -/
def cornerCutGridPair (i j : ℕ) : ℕ × ℕ :=
  (j / cornerLayerWidth (i+1), j / cornerLayerWidth i)

private theorem div_eq_iff_cell {j d a : ℕ} (hd : 0 < d) :
    j / d = a ↔ a*d ≤ j ∧ j < (a+1)*d := by
  rw [← Nat.le_div_iff_mul_le hd, ← Nat.div_lt_iff_lt_mul hd]
  omega

private theorem card_grid_fiber {w d a : ℕ} (hd : 0 < d) (ha : a < w) :
    ((Finset.range (w*d)).filter fun j => j / d = a).card = d := by
  have he : ((Finset.range (w*d)).filter fun j => j / d = a) =
      Finset.Ico (a*d) ((a+1)*d) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, div_eq_iff_cell hd, Finset.mem_Ico]
    have hb : (a+1)*d ≤ w*d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt ha)
    omega
  rw [he, Nat.card_Ico, Nat.add_mul, Nat.one_mul]
  omega

/-- Both marginals of the joint grid law are exactly uniform, with the
indicated numbers of equally weighted cells in each fiber. -/
theorem cornerCutGrid_marginals (i : ℕ) :
    (∀ a < cornerLayerWidth i,
      ((Finset.range (cornerCutGridSize i)).filter fun j => (cornerCutGridPair i j).1 = a).card =
        cornerLayerWidth (i+1)) ∧
    (∀ b < cornerLayerWidth (i+1),
      ((Finset.range (cornerCutGridSize i)).filter fun j => (cornerCutGridPair i j).2 = b).card =
        cornerLayerWidth i) := by
  constructor
  · intro a ha
    exact card_grid_fiber (by unfold cornerLayerWidth; omega) ha
  · intro b hb
    unfold cornerCutGridSize cornerCutGridPair
    rw [Nat.mul_comm]
    exact card_grid_fiber (by unfold cornerLayerWidth; omega) hb

/-- A pair has positive grid mass precisely when the two label intervals
overlap in positive length. -/
theorem cornerCutGrid_positive_iff (i a b : ℕ)
    (ha : a < cornerLayerWidth i) (_hb : b < cornerLayerWidth (i+1)) :
    (∃ j < cornerCutGridSize i, cornerCutGridPair i j = (a,b)) ↔
      max (a*cornerLayerWidth (i+1)) (b*cornerLayerWidth i) <
        min ((a+1)*cornerLayerWidth (i+1)) ((b+1)*cornerLayerWidth i) := by
  have hw : 0 < cornerLayerWidth i := by unfold cornerLayerWidth; omega
  have hw' : 0 < cornerLayerWidth (i+1) := by unfold cornerLayerWidth; omega
  constructor
  · rintro ⟨j,_,hj⟩
    have h1 := (div_eq_iff_cell hw').mp (congrArg Prod.fst hj)
    have h2 := (div_eq_iff_cell hw).mp (congrArg Prod.snd hj)
    exact (max_le h1.1 h2.1).trans_lt (lt_min h1.2 h2.2)
  · intro h
    let j := max (a*cornerLayerWidth (i+1)) (b*cornerLayerWidth i)
    change j < _ at h
    refine ⟨j, (h.trans_le (min_le_left _ _)).trans_le
      (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha)), Prod.ext ?_ ?_⟩
    · exact (div_eq_iff_cell hw').mpr ⟨le_max_left _ _, h.trans_le (min_le_left _ _)⟩
    · exact (div_eq_iff_cell hw).mpr ⟨le_max_right _ _, h.trans_le (min_le_right _ _)⟩

/-- Local constraints on the floor-induced transitions, written without
subtraction since the second index is no smaller than the first. -/
theorem cornerCutGrid_pair_constraints (i j : ℕ) (hj : j < cornerCutGridSize i) :
    let a := (cornerCutGridPair i j).1
    let b := (cornerCutGridPair i j).2
    a < cornerLayerWidth i ∧ b < cornerLayerWidth (i+1) ∧
      a ≤ b ∧ b ≤ a+2 ∧ (a < i → b ≤ a+1) ∧ (i < a → a+1 ≤ b) := by
  let a := (cornerCutGridPair i j).1
  let b := (cornerCutGridPair i j).2
  have hw : 0 < cornerLayerWidth i := by unfold cornerLayerWidth; omega
  have hw' : 0 < cornerLayerWidth (i+1) := by unfold cornerLayerWidth; omega
  have ha : a < cornerLayerWidth i := (Nat.div_lt_iff_lt_mul hw').mpr hj
  have hb : b < cornerLayerWidth (i+1) :=
    (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [cornerCutGridSize, Nat.mul_comm] using hj)
  have hap := (div_eq_iff_cell hw').mp (show j / cornerLayerWidth (i+1) = a from rfl)
  change a < _ ∧ b < _ ∧ a ≤ b ∧ b ≤ a+2 ∧ (a < i → b ≤ a+1) ∧ (i < a → a+1 ≤ b)
  refine ⟨ha,hb,(Nat.le_div_iff_mul_le hw).mpr ?_,
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr ?_), ?_,?_⟩
  · calc
      a*cornerLayerWidth i ≤ a*cornerLayerWidth (i+1) :=
        Nat.mul_le_mul_left _ (by unfold cornerLayerWidth; omega)
      _ ≤ j := hap.1
  · apply hap.2.trans_le
    unfold cornerLayerWidth at ha ⊢
    nlinarith
  · intro hai
    apply Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr ?_)
    apply hap.2.trans_le
    unfold cornerLayerWidth
    nlinarith
  · intro hia
    apply (Nat.le_div_iff_mul_le hw).mpr
    apply le_trans _ hap.1
    unfold cornerLayerWidth
    nlinarith

/-- Every lower-half index can stay fixed or increase by one, and both
transitions have positive mass. -/
theorem cornerCutGrid_lower_moves (i a : ℕ) (ha : a ≤ i) :
    (∃ j < cornerCutGridSize i, cornerCutGridPair i j = (a,a)) ∧
    (∃ j < cornerCutGridSize i, cornerCutGridPair i j = (a,a+1)) := by
  have hw : 0 < cornerLayerWidth i := by unfold cornerLayerWidth; omega
  have hw' : 0 < cornerLayerWidth (i+1) := by unfold cornerLayerWidth; omega
  constructor
  · refine ⟨a * cornerLayerWidth (i+1), Nat.mul_lt_mul_of_pos_right ?_ hw',
      Prod.ext ((div_eq_iff_cell hw').mpr ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (by omega) hw'⟩)
        ((div_eq_iff_cell hw).mpr ⟨?_,?_⟩)⟩
    all_goals simp only [cornerCutGridSize, cornerLayerWidth]
    all_goals nlinarith
  · refine ⟨(a+1) * cornerLayerWidth i, ?_, Prod.ext
      ((div_eq_iff_cell hw').mpr ⟨?_,?_⟩)
      ((div_eq_iff_cell hw).mpr ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (by omega) hw⟩)⟩
    all_goals simp only [cornerCutGridSize, cornerLayerWidth]
    all_goals nlinarith

private theorem div_reflect_grid {w d j : ℕ} (hd : 0 < d) (hj : j < w*d) :
    (w*d-1-j)/d = w-1-j/d := by
  let a := j/d
  let b := w-1-a
  have ha : a < w := (Nat.div_lt_iff_lt_mul hd).mpr hj
  have hab : a+b+1 = w := by dsimp [b]; omega
  have hM : w*d = a*d+b*d+d := by rw [← hab, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hA := (div_eq_iff_cell hd).mp (show j/d = a from rfl)
  change (w*d-1-j)/d = b
  apply (div_eq_iff_cell hd).mpr
  rw [Nat.add_mul, Nat.one_mul] at hA ⊢
  omega

/-- Reflection sends each cell to the opposite cell and simultaneously
reverses the indices on both layers. -/
theorem cornerCutGrid_reflect (i j : ℕ) (hj : j < cornerCutGridSize i) :
    cornerCutGridPair i (cornerCutGridSize i-1-j) =
      (cornerLayerWidth i-1-(cornerCutGridPair i j).1,
        cornerLayerWidth (i+1)-1-(cornerCutGridPair i j).2) := by
  have hw : 0 < cornerLayerWidth i := by unfold cornerLayerWidth; omega
  have hw' : 0 < cornerLayerWidth (i+1) := by unfold cornerLayerWidth; omega
  apply Prod.ext
  · exact div_reflect_grid hw' hj
  · unfold cornerCutGridPair cornerCutGridSize
    change (cornerLayerWidth i * cornerLayerWidth (i+1)-1-j) / cornerLayerWidth i = _
    rw [Nat.mul_comm (cornerLayerWidth i)]
    exact div_reflect_grid hw (by simpa [cornerCutGridSize, Nat.mul_comm] using hj)

/-- The natural-division labels agree with the two actual floors at the
left endpoint of each grid cell, over any ordered field with floors. -/
theorem cornerCutGridPair_eq_floors {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] (i j : ℕ) :
    let U : K := (j : K) / (cornerCutGridSize i : K)
    cornerCutGridPair i j =
      (⌊(cornerLayerWidth i : K) * U⌋₊, ⌊(cornerLayerWidth (i+1) : K) * U⌋₊) := by
  have hw : (cornerLayerWidth i : K) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold cornerLayerWidth; omega)
  have hw' : (cornerLayerWidth (i+1) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold cornerLayerWidth; omega)
  dsimp [cornerCutGridSize, cornerCutGridPair]
  rw [Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hw,
    mul_comm (cornerLayerWidth i : K) (cornerLayerWidth (i+1) : K),
    ← mul_div_assoc, mul_div_mul_left _ _ hw',
    Nat.floor_div_eq_div, Nat.floor_div_eq_div]

end IsingInAField
