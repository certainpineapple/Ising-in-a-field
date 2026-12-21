import IsingInAField.CriticalStableCutManuscriptSign
import IsingInAField.CriticalCyclicCutSchmidtRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

open Matrix

namespace IsingInAField
namespace CornerActualScan

private theorem binary_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hz := ZMod.val_lt z
  by_cases h : z.val = 0
  · exact Or.inl (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
  · right
    apply ZMod.val_injective 2
    rw [ZMod.val_one]
    omega

private noncomputable def binaryCharacter {q : ℕ} (x : Fin q → ZMod 2) :
    Multiplicative (Fin q → ZMod 2) →* ℝ where
  toFun y := (-1 : ℝ) ^ (dotProduct x y.toAdd).val
  map_one' := by
    change (-1 : ℝ) ^ (dotProduct x 0).val = 1
    simp
  map_mul' y z := by
    rw [toAdd_mul, dotProduct_add]
    rcases binary_cases (dotProduct x y.toAdd) with hy | hy <;>
      rcases binary_cases (dotProduct x z.toAdd) with hz | hz <;>
      rw [hy, hz] <;> simp only [show (1 : ZMod 2) + 1 = 0 by decide, add_zero, zero_add,
        ZMod.val_zero, ZMod.val_one] <;> norm_num

private theorem binaryCharacter_injective {q : ℕ} :
    Function.Injective (binaryCharacter (q := q)) := by
  intro x y h
  funext i
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))
  change (-1 : ℝ) ^ (dotProduct x (Pi.single i 1)).val =
    (-1 : ℝ) ^ (dotProduct y (Pi.single i 1)).val at he
  rw [dotProduct_single_one, dotProduct_single_one] at he
  rcases binary_cases (x i) with hx | hx <;>
    rcases binary_cases (y i) with hy | hy <;> norm_num [hx, hy, ZMod.val_one] at he ⊢

/-- E23, after the reordering formula. The real sign matrix has one
independent row per character in the image of the transpose over F₂. -/
theorem criticalBinarySign_rank {p q : ℕ} (B : Matrix (Fin p) (Fin q) (ZMod 2)) :
    (Matrix.of fun (x : Fin p → ZMod 2) (y : Fin q → ZMod 2) =>
      (-1 : ℝ) ^ (dotProduct x (B.mulVec y)).val).rank = 2 ^ B.rank := by
  classical
  let W := LinearMap.range Bᵀ.mulVecLin
  let C : Matrix W (Fin q → ZMod 2) ℝ :=
    Matrix.of fun x y => (-1 : ℝ) ^ (dotProduct x.val y).val
  have hC : LinearIndependent ℝ C.row :=
    (linearIndependent_monoidHom (Multiplicative (Fin q → ZMod 2)) ℝ).comp
      (fun x : W => binaryCharacter x.val)
      (binaryCharacter_injective.comp Subtype.val_injective)
  let S : Matrix (Fin p → ZMod 2) (Fin q → ZMod 2) ℝ :=
    Matrix.of fun x y => (-1 : ℝ) ^ (dotProduct x (B.mulVec y)).val
  have hr : Set.range S.row = Set.range C.row := by
    apply Set.ext
    intro v
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨Bᵀ.mulVecLin x, x, rfl⟩, ?_⟩
      funext y
      change (-1 : ℝ) ^ (dotProduct (Bᵀ.mulVec x) y).val = _
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      rfl
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      funext y
      change _ = (-1 : ℝ) ^ (dotProduct (Bᵀ.mulVec x) y).val
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      rfl
  change S.rank = _
  trans C.rank
  · rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hr]
  · rw [hC.rank_matrix, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    change 2 ^ Bᵀ.rank = _
    rw [Matrix.rank_transpose]

/-- On a stable cut the character labels already suffice to bound the
Schmidt rank, even without any assumption on the geometry of the cut. -/
theorem criticalStableCut_schmidtRank_binary {p q : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (hs : criticalStableCut σ) (w : Bits (p+q) → ℂ) :
    (criticalCutCoefficients p q ((criticalFermionicReorder σ).mulVec w)).rank ≤
      2 ^ (criticalStableCutBinaryMatrix σ).rank * (criticalSpinCutCoefficients σ w).rank := by
  classical
  let B := criticalStableCutBinaryMatrix σ
  let W := LinearMap.range Bᵀ.mulVecLin
  let bits {n : ℕ} (a : Bits n) : Fin n → ZMod 2 := fun i => if a i then 1 else 0
  let r (a : Bits p) : W := ⟨Bᵀ.mulVecLin (bits a), bits a, rfl⟩
  let z (b : Bits q) (u : W) := (-1 : ℂ) ^ (dotProduct u.val (bits b)).val
  have hsign (a : Bits p) (b : Bits q) :
      (-1 : ℂ)^criticalOccupiedInversions σ
        ((criticalReorderedBits σ).symm (Fin.append a b)) = z b (r a) := by
    have h := criticalStableCut_manuscript_sign σ hs a b
    simp only [criticalFermionicReorder, Matrix.of_apply, Equiv.apply_symm_apply,
      if_true] at h
    change _ = (-1 : ℂ) ^ (dotProduct (Bᵀ.mulVec (bits a)) (bits b)).val
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    exact h
  have h := criticalRank_row_sector_multiplier (criticalSpinCutCoefficients σ w) r z
  have hc : Fintype.card W = 2 ^ B.rank := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    change 2 ^ Bᵀ.rank = _
    rw [Matrix.rank_transpose]
  rw [hc] at h
  convert h using 2
  ext a b
  simp only [criticalCutCoefficients, Matrix.of_apply, criticalFermionicReorder_mulVec_eq,
    hsign, criticalSpinCutCoefficients]

private theorem binary_rank_of_rows {p q m : ℕ}
    (B : Matrix (Fin p) (Fin q) (ZMod 2)) (label : Fin p → Fin m)
    (rows : Fin m → Fin q → ZMod 2)
    (h : ∀ i j, B i j = rows (label i) j) : B.rank ≤ m := by
  let A : Matrix (Fin p) (Fin m) (ZMod 2) :=
    Matrix.of fun i k => if label i = k then 1 else 0
  have he : B = A * Matrix.of rows := by
    ext i j
    simp [Matrix.mul_apply, A, h]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans A.rank_le_width

/-- For a cyclic cut, one side has no arc split by site zero. The
incidence matrix then has at most m different rows or columns. -/
theorem criticalStableCyclicCut_binaryRank_le {p q m : ℕ}
    (σ : Equiv.Perm (Fin (p+q)))
    (rowLabel : Fin p → Fin m) (colLabel : Fin q → Fin m)
    (rowStart rowEnd colStart colEnd : Fin m → Fin (p+q))
    (hr : ∀ i, criticalCyclicArc (rowStart (rowLabel i)) (rowEnd (rowLabel i))
      (σ.symm (Fin.castAdd q i)))
    (hc : ∀ j, criticalCyclicArc (colStart (colLabel j)) (colEnd (colLabel j))
      (σ.symm (Fin.natAdd p j)))
    (hd : ∀ u v x, criticalCyclicArc (rowStart u) (rowEnd u) x →
      ¬ criticalCyclicArc (colStart v) (colEnd v) x) :
    (criticalStableCutBinaryMatrix σ).rank ≤ m := by
  by_cases hcol : ∀ v, colStart v ≤ colEnd v
  · rw [← Matrix.rank_transpose]
    apply binary_rank_of_rows _ colLabel
      (fun v i => if colEnd v < σ.symm (Fin.castAdd q i) then 1 else 0)
    intro j i
    let v := colLabel j
    let x := σ.symm (Fin.castAdd q i)
    let y := σ.symm (Fin.natAdd p j)
    have hy : colStart v ≤ y ∧ y ≤ colEnd v := by
      simpa [criticalCyclicArc, hcol] using hc j
    have hx : ¬ (colStart v ≤ x ∧ x ≤ colEnd v) := by
      simpa [criticalCyclicArc, hcol] using hd (rowLabel i) v x (hr i)
    have he : y < x ↔ colEnd v < x :=
      ⟨fun h => lt_of_not_ge (fun hh => hx ⟨hy.1.trans h.le, hh⟩),
       fun h => lt_of_le_of_lt hy.2 h⟩
    change (if y < x then (1 : ZMod 2) else 0) = _
    exact if_congr he rfl rfl
  · push_neg at hcol
    obtain ⟨v, hv⟩ := hcol
    have hrow (u : Fin m) : rowStart u ≤ rowEnd u := by
      refine Classical.byContradiction fun hu => ?_
      let x : Fin (p+q) := ⟨0, Nat.zero_lt_of_lt (colEnd v).isLt⟩
      have hzero (a : Fin (p+q)) : x ≤ a := Nat.zero_le _
      have hR : criticalCyclicArc (rowStart u) (rowEnd u) x := by
        rw [criticalCyclicArc, if_neg hu]
        exact Or.inr (hzero _)
      have hC : criticalCyclicArc (colStart v) (colEnd v) x := by
        rw [criticalCyclicArc, if_neg (not_le_of_gt hv)]
        exact Or.inr (hzero _)
      exact hd u v x hR hC
    apply binary_rank_of_rows _ rowLabel
      (fun u j => if σ.symm (Fin.natAdd p j) < rowStart u then 1 else 0)
    intro i j
    let u := rowLabel i
    let x := σ.symm (Fin.castAdd q i)
    let y := σ.symm (Fin.natAdd p j)
    have hx : rowStart u ≤ x ∧ x ≤ rowEnd u := by
      simpa [criticalCyclicArc, hrow] using hr i
    have hy : ¬ (rowStart u ≤ y ∧ y ≤ rowEnd u) := by
      simpa [criticalCyclicArc, hrow] using fun hp => hd u (colLabel j) y hp (hc j)
    have he : y < x ↔ y < rowStart u :=
      ⟨fun h => lt_of_not_ge (fun hh => hy ⟨hh, h.le.trans hx.2⟩),
       fun h => lt_of_lt_of_le h hx.1⟩
    change (if y < x then (1 : ZMod 2) else 0) = _
    exact if_congr he rfl rfl

end CornerActualScan
end IsingInAField
