import IsingInAField.CornerScanMinimumProfile
import IsingInAField.CornerCauchyBinet

open Matrix
open scoped BigOperators

namespace IsingInAField

variable {N : ℕ} {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]

/-- Tensor product of the one-bit upper triangular matrix with entries
(1,q,0,r), in the Boolean bit basis. -/
def cornerBasisMatrix (N : ℕ) (q r : K) : Matrix (Fin N → Bool) (Fin N → Bool) K :=
  Matrix.of fun a b => ∏ i, if a i then (if b i then r else 0) else if b i then q else 1

private theorem cutBitSet_mem_val (x : Fin N → Bool) (i : Fin N) :
    i.val ∈ cornerCutBitSet x ↔ x i = true := by
  simp [cornerCutBitSet, Fin.val_inj]

theorem cornerBasisMatrix_eq_zero_of_bitSet_nsubset (q r : K) (a b : Fin N → Bool)
    (h : ¬ cornerCutBitSet a ⊆ cornerCutBitSet b) :
    cornerBasisMatrix N q r a b = 0 := by
  classical
  obtain ⟨j,ha,hb⟩ := Finset.not_subset.mp h
  obtain ⟨i,hi,hji⟩ := Finset.mem_map.mp ha
  change i.val = j at hji
  have hea : a i = true := (cutBitSet_mem_val a i).mp (hji ▸ ha)
  have heb : b i = false := by
    cases he : b i
    · rfl
    · exact False.elim (hb (hji ▸ (cutBitSet_mem_val b i).mpr he))
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hea,heb])

private theorem cornerBasisMatrix_diagonal (q r : K) (a : Fin N → Bool) :
    cornerBasisMatrix N q r a a = r^(cornerCutBitSet a).card := by
  classical
  rw [cornerBasisMatrix, Matrix.of_apply, cornerCutBitSet, Finset.card_map]
  trans ∏ i ∈ Finset.univ.filter (fun i => a i = true), r
  · rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : a i <;> simp_all
  · simp

/-- The principal exterior entry of W is the product of its diagonal
one-bit factors over the family. -/
theorem cornerExteriorMatrix_basis_diagonal (q r : K)
    (F : CornerExteriorFamily (Fin N → Bool) n) :
    cornerExteriorMatrix (n := n) (cornerBasisMatrix N q r) F F =
      ∏ a : n, r^(cornerCutBitSet (F.embedding a)).card := by
  classical
  change ((cornerBasisMatrix N q r).submatrix F.embedding F.embedding).det = _
  rw [Matrix.det_apply, Finset.sum_eq_single (Equiv.refl n)]
  · simp [cornerBasisMatrix_diagonal]
  · intro σ _ hσ
    by_contra hn
    let w (i : n) := (cornerCutBitSet (F.embedding i)).card
    have hsub (i : n) : cornerCutBitSet (F.embedding (σ i)) ⊆ cornerCutBitSet (F.embedding i) := by
      by_contra hs
      have hzero := cornerBasisMatrix_eq_zero_of_bitSet_nsubset q r _ _ hs
      apply hn
      rw [Finset.prod_eq_zero (f := fun j =>
        (cornerBasisMatrix N q r).submatrix F.embedding F.embedding (σ j) j)
        (Finset.mem_univ i) hzero,smul_zero]
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      apply Classical.byContradiction
      intro ha
      exact hσ (Equiv.ext (fun x => Classical.not_not.mp (not_exists.mp ha x)))
    have hs : cornerCutBitSet (F.embedding (σ i)) ⊂ cornerCutBitSet (F.embedding i) :=
      (Finset.ssubset_iff_subset_ne).mpr ⟨hsub i,fun h =>
        hi (F.embedding.injective (cornerCutBitSet_injective N h))⟩
    have hlt : (∑ j, w (σ j)) < ∑ j, w j :=
      Finset.sum_lt_sum (fun j _ => Finset.card_le_card (hsub j))
        ⟨i,Finset.mem_univ _,Finset.card_lt_card hs⟩
    exact hlt.ne (Fintype.sum_equiv σ _ _ (fun j => rfl))
  · simp

/-- A downward-closed basis family spans a W-invariant subspace. In
exterior coordinates its column has just its principal entry. -/
theorem cornerExteriorMatrix_basis_eq_zero_off_downwardClosed (q r : K)
    (F G : CornerExteriorFamily (Fin N → Bool) n)
    (hG : CornerFamilyDownwardClosed (cornerFamilyOfBits G.embedding)) (hne : F ≠ G) :
    cornerExteriorMatrix (n := n) (cornerBasisMatrix N q r) F G = 0 := by
  classical
  have hsub : ¬ F.val ⊆ G.val := fun h =>
    hne (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [F.property,G.property])))
  obtain ⟨x,hxF,hxG⟩ := Finset.not_subset.mp hsub
  let i : n := F.enumeration.symm ⟨x,hxF⟩
  have hi : F.embedding i = x := by
    change (F.enumeration (F.enumeration.symm ⟨x,hxF⟩)).val = _
    rw [Equiv.apply_symm_apply]
  change ((cornerBasisMatrix N q r).submatrix F.embedding G.embedding).det = 0
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  change cornerBasisMatrix N q r (F.embedding i) (G.embedding j) = 0
  rw [hi]
  apply cornerBasisMatrix_eq_zero_of_bitSet_nsubset
  intro h
  have hj : cornerCutBitSet (G.embedding j) ∈ cornerFamilyOfBits G.embedding :=
    Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  obtain ⟨k,_,hk⟩ := Finset.mem_map.mp (hG hj h)
  have he : G.embedding k = x := cornerCutBitSet_injective N hk
  exact hxG (he ▸ (G.enumeration k).property)

end IsingInAField
