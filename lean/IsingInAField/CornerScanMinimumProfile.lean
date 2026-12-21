import IsingInAField.CornerMinimumFamilies
import IsingInAField.CornerScanHistory
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace IsingInAField

variable {n : Type*} [Fintype n] {N m : ℕ}

/-- The family of selected Boolean strings, converted to the finite
subsets used by the odd-weight bound. -/
def cornerFamilyOfBits (e : n ↪ (Fin N → Bool)) : Finset (Finset ℕ) :=
  Finset.univ.map (e.trans ⟨cornerCutBitSet, cornerCutBitSet_injective N⟩)

/-- The occupation count on a fixed bit among the selected strings. -/
def cornerFamilyBitCount (e : n ↪ (Fin N → Bool)) (j : Fin N) : ℕ :=
  ∑ i : n, if e i j then 1 else 0

theorem oddFamilyWeight_cornerFamilyOfBits (e : n ↪ (Fin N → Bool)) :
    oddFamilyWeight (cornerFamilyOfBits e) =
      ∑ j : Fin N, (2*j.val+1) * cornerFamilyBitCount e j := by
  rw [oddFamilyWeight, cornerFamilyOfBits, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    oddSubsetWeight_cornerCutBitSet, cornerCutBitExponent_apply, cornerFamilyBitCount, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem isMinimumCornerFamily_iff_bitCounts (e : n ↪ (Fin N → Bool)) :
    IsMinimumCornerFamily N (cornerFamilyOfBits e) ↔
      (∑ j : Fin N, (2*j.val+1) * cornerFamilyBitCount e j) =
        cornerFiniteMinimumWeight (Fintype.card n) N := by
  unfold IsMinimumCornerFamily
  rw [oddFamilyWeight_cornerFamilyOfBits]
  have hc : (cornerFamilyOfBits e).card = Fintype.card n := by simp [cornerFamilyOfBits]
  rw [hc]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro S hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
  exact cornerCutBitSet_subset_range (e i)

/-- When the multiplicities of a nonzero leading coefficient are constant
on each layer, matching the occupation counts at any cut suffices to
make its intermediate family minimizing. The constancy hypothesis is
about that coefficient, not about arbitrary expanded paths. -/
theorem cornerFamilyOfBits_minimum_of_layerProfile
    (e : n ↪ (Fin N → Bool)) (a : (i : Fin N) → Fin (cornerLayerWidth i.val))
    (d : CornerScanSite N → ℕ)
    (hconst : ∀ (i : Fin N) (r s : Fin (cornerLayerWidth i.val)), d ⟨i,r⟩ = d ⟨i,s⟩)
    (hdegree : (∑ v : CornerScanSite N, d v) = cornerFiniteMinimumWeight (Fintype.card n) N)
    (hmatch : ∀ i, cornerFamilyBitCount e i = d ⟨i,a i⟩) :
    IsMinimumCornerFamily N (cornerFamilyOfBits e) := by
  rw [isMinimumCornerFamily_iff_bitCounts, ← hdegree, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [hmatch]
  have he : (∑ r : Fin (cornerLayerWidth i.val), d ⟨i,r⟩) =
      ∑ _r : Fin (cornerLayerWidth i.val), d ⟨i,a i⟩ :=
    Finset.sum_congr rfl (fun r _ => hconst i r (a i))
  rw [he, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, cornerLayerWidth]

/-- Typed count propagation through an arbitrary chronological scan.
At an unchanged bit the count is carried. At a changed bit it is set by
the exponent of the newly introduced variable. -/
theorem cornerScan_counts_match_all_cuts
    (p : Fin (m+1) → (i : Fin N) → Fin (cornerLayerWidth i.val))
    (e : Fin (m+1) → n ↪ (Fin N → Bool)) (d : CornerScanSite N → ℕ)
    (h₀ : ∀ i, cornerFamilyBitCount (e 0) i = d ⟨i,p 0 i⟩)
    (hcarry : ∀ t : Fin m, ∀ i, p t.castSucc i = p t.succ i →
      cornerFamilyBitCount (e t.succ) i = cornerFamilyBitCount (e t.castSucc) i)
    (hnew : ∀ t : Fin m, ∀ i, p t.castSucc i ≠ p t.succ i →
      cornerFamilyBitCount (e t.succ) i = d ⟨i,p t.succ i⟩) :
    ∀ t i, cornerFamilyBitCount (e t) i = d ⟨i,p t i⟩ := by
  have hh (k : ℕ) : ∀ hk : k < m+1, ∀ i,
      cornerFamilyBitCount (e ⟨k,hk⟩) i = d ⟨i,p ⟨k,hk⟩ i⟩ := by
    induction k with
    | zero => exact fun _ i => h₀ i
    | succ k ih =>
      intro hk i
      let t : Fin m := ⟨k,by omega⟩
      change cornerFamilyBitCount (e t.succ) i = d ⟨i,p t.succ i⟩
      by_cases he : p t.castSucc i = p t.succ i
      · have hh : cornerFamilyBitCount (e t.castSucc) i = d ⟨i,p t.castSucc i⟩ :=
          ih t.castSucc.isLt i
        rw [hcarry t i he, hh, he]
      · exact hnew t i he
  exact fun t => hh t.val t.isLt

/-- Any bit carried unchanged by a nonzero update determinant has equal
occupation counts on the two selected families. -/
theorem cornerFamilyBitCount_eq_of_sparse_det_ne_zero
    {K : Type*} [CommRing K] [DecidableEq n] (e f : n ↪ (Fin N → Bool))
    (j : Fin N) (M : Matrix n n K)
    (hzero : ∀ i l, e i j ≠ f l j → M i l = 0) (hm : M.det ≠ 0) :
    cornerFamilyBitCount e j = cornerFamilyBitCount f j := by
  classical
  have hmatching : ∃ σ : Equiv.Perm n, ∀ i, e (σ i) j = f i j := by
    by_contra! h
    apply hm
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨i,hi⟩ := h σ
    rw [Finset.prod_eq_zero (f := fun k => M (σ k) k) (Finset.mem_univ i)
      (hzero _ _ hi), smul_zero]
  obtain ⟨σ,hσ⟩ := hmatching
  unfold cornerFamilyBitCount
  rw [← Equiv.sum_comp (σ : n ≃ n) (fun i : n => if e i j then (1 : ℕ) else 0)]
  simp_rw [hσ]

end IsingInAField
