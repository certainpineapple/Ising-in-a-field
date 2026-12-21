import IsingInAField.CornerCutDeterminant
import IsingInAField.OddCount

open MvPolynomial Matrix
open scoped BigOperators

namespace IsingInAField

/-- The strings on an N-site cut are represented as finite subsets of the
zero-indexed layers they occupy. -/
def cornerCutBitSet {N : ℕ} (s : Fin N → Bool) : Finset ℕ :=
  (Finset.univ.filter fun j => s j = true).map ⟨Fin.val, Fin.val_injective⟩

theorem cornerCutBitSet_injective (N : ℕ) :
    Function.Injective (@cornerCutBitSet N) := by
  intro s t h
  funext i
  have hi (a : Fin N → Bool) : i.val ∈ cornerCutBitSet a ↔ a i = true := by
    simp only [cornerCutBitSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨j,hj,hji⟩
      exact Fin.val_injective hji ▸ hj
    · intro h'
      exact ⟨i,h',rfl⟩
  have he := (hi s).symm.trans ((h ▸ Iff.rfl : i.val ∈ cornerCutBitSet s ↔
    i.val ∈ cornerCutBitSet t).trans (hi t))
  cases hs : s i <;> cases ht : t i <;> simp_all

theorem cornerCutBitSet_subset_range {N : ℕ} (s : Fin N → Bool) :
    cornerCutBitSet s ⊆ Finset.range N := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
  exact Finset.mem_range.mpr i.isLt

/-- Occupation exponents of a Boolean cut string. -/
noncomputable def cornerCutBitExponent {N : ℕ} (s : Fin N → Bool) : Fin N →₀ ℕ :=
  ∑ j : Fin N, Finsupp.single j (if s j then 1 else 0)

@[simp] theorem cornerCutBitExponent_apply {N : ℕ} (s : Fin N → Bool) (j : Fin N) :
    cornerCutBitExponent s j = if s j then 1 else 0 := by
  simp [cornerCutBitExponent, Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem oddSubsetWeight_cornerCutBitSet {N : ℕ} (s : Fin N → Bool) :
    oddSubsetWeight (cornerCutBitSet s) =
      ∑ j : Fin N, (2*j.val+1) * cornerCutBitExponent s j := by
  rw [oddSubsetWeight, cornerCutBitSet, Finset.sum_map, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases h : s j <;> simp [h]

/-- The minimum total odd weight over k distinct subsets of the N layers. -/
noncomputable def cornerFiniteMinimumWeight (k N : ℕ) : ℕ :=
  sInf {E | ∃ F : Finset (Finset ℕ), F.card = k ∧
    (∀ S ∈ F, S ⊆ Finset.range N) ∧ oddFamilyWeight F = E}

theorem cornerFiniteMinimumWeight_le {F : Finset (Finset ℕ)} {N : ℕ}
    (hF : ∀ S ∈ F, S ⊆ Finset.range N) :
    cornerFiniteMinimumWeight F.card N ≤ oddFamilyWeight F :=
  Nat.sInf_le (show oddFamilyWeight F ∈ {E | ∃ G : Finset (Finset ℕ), G.card = F.card ∧
    (∀ S ∈ G, S ⊆ Finset.range N) ∧ oddFamilyWeight G = E} from ⟨F,rfl,hF,rfl⟩)

/-- The exact weighted cut bound for a finite Boolean middle factorization.
The strings extracted from the determinant form an actual admissible
family in the definition of the finite minimum. -/
theorem cornerCutCost_of_factored_det_coeff_ne_zero
    {n β K : Type*} [Fintype n] [DecidableEq n] [CommRing K] {N : ℕ}
    (A : Matrix n (Fin N → Bool) (MvPolynomial β K))
    (B : Matrix (Fin N → Bool) n (MvPolynomial β K))
    (m : (Fin N ⊕ β) →₀ ℕ)
    (hm : coeff m (cutFactoredMatrix A B cornerCutBitExponent).det ≠ 0) :
    cornerFiniteMinimumWeight (Fintype.card n) N ≤
      ∑ j : Fin N, (2*j.val+1) * m (Sum.inl j) := by
  classical
  obtain ⟨p,hp⟩ := cutFactoredMatrix_coeff_det_ne_zero A B cornerCutBitExponent m hm
  let g : n ↪ Finset ℕ := p.trans ⟨cornerCutBitSet, cornerCutBitSet_injective N⟩
  let F := Finset.univ.map g
  have hc : F.card = Fintype.card n := by simp [F]
  have hb : ∀ S ∈ F, S ⊆ Finset.range N := by
    intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hS
    exact cornerCutBitSet_subset_range (p i)
  rw [← hc]
  apply (cornerFiniteMinimumWeight_le hb).trans_eq
  rw [oddFamilyWeight, show F = Finset.univ.map g from rfl, Finset.sum_map]
  simp only [g, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    oddSubsetWeight_cornerCutBitSet, hp, Finset.mul_sum]
  rw [Finset.sum_comm]

end IsingInAField
