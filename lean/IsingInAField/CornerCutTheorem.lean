import IsingInAField.CornerCutPhysical
import IsingInAField.CornerCutEquality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma

open MvPolynomial Matrix
open scoped BigOperators

namespace IsingInAField

private abbrev CornerLayerPositions (N : ℕ) :=
  Σ i : Fin N, Fin (cornerLayerWidth i.val)

private def physicalLayerVertex {N : ℕ} (u : CornerLayerPositions N) :
    FiniteCornerVertex N :=
  let p := cornerLayerVertex u.1.val u.2.val
  have hp : max p.1 p.2 = u.1.val := (cornerLayerVertex_coordinates _ _ u.2.isLt).1
  (⟨p.1, lt_of_le_of_lt (le_max_left _ _) (hp.symm ▸ u.1.isLt)⟩,
    ⟨p.2, lt_of_le_of_lt (le_max_right _ _) (hp.symm ▸ u.1.isLt)⟩)

private theorem physicalLayerVertex_val {N : ℕ} (u : CornerLayerPositions N) :
    finiteCornerVal (physicalLayerVertex u) = cornerLayerVertex u.1.val u.2.val := rfl

private def physicalLayerPosition {N : ℕ} (p : FiniteCornerVertex N) : CornerLayerPositions N :=
  let v := finiteCornerVal p
  ⟨⟨cornerGridLayer v, max_lt p.1.isLt p.2.isLt⟩,
    ⟨cornerGridIndex v, cornerGridIndex_lt_width v⟩⟩

/-- The manuscript's layer enumeration is a bijection of the finite corner. -/
private def physicalLayerEquiv (N : ℕ) : CornerLayerPositions N ≃ FiniteCornerVertex N where
  toFun := physicalLayerVertex
  invFun := physicalLayerPosition
  left_inv u := by
    obtain ⟨hl,hi⟩ := cornerLayerVertex_coordinates u.1.val u.2.val u.2.isLt
    change (⟨_,_⟩ : CornerLayerPositions N) = u
    apply Sigma.ext
    · apply Fin.ext
      exact hl
    · exact (Fin.heq_ext_iff (congrArg cornerLayerWidth hl)).mpr hi
  right_inv p := by
    have h := cornerLayerVertex_layer_index (finiteCornerVal p)
    have he : finiteCornerVal (physicalLayerVertex (physicalLayerPosition p)) = finiteCornerVal p := h
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

private def physicalLayerMultiplicity {N : ℕ} (m : FiniteCornerVertex N →₀ ℕ) (i b : ℕ) : ℕ :=
  if hi : i < N then
    if hb : b < cornerLayerWidth i then m (physicalLayerVertex ⟨⟨i,hi⟩,⟨b,hb⟩⟩) else 0
  else 0

private theorem physicalLayerMultiplicity_apply {N : ℕ} (m : FiniteCornerVertex N →₀ ℕ)
    (s : CornerLayerPositions N) :
    physicalLayerMultiplicity m s.1.val s.2.val = m (physicalLayerVertex s) := by
  rcases s with ⟨i,b⟩
  simp [physicalLayerMultiplicity, i.isLt, b.isLt]

private theorem physicalLayerTotal {N : ℕ} (m : FiniteCornerVertex N →₀ ℕ) :
    cornerLayerTotal N (physicalLayerMultiplicity m) = ∑ v : FiniteCornerVertex N, m v := by
  unfold cornerLayerTotal
  rw [← Fin.sum_univ_eq_sum_range]
  trans ∑ s : CornerLayerPositions N, m (physicalLayerVertex s)
  · change _ = ∑ s : (Σ i : Fin N, Fin (cornerLayerWidth i.val)), m (physicalLayerVertex s)
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro b _
    exact physicalLayerMultiplicity_apply m ⟨i,b⟩
  · exact Fintype.sum_equiv (physicalLayerEquiv N) _ _ (fun _ => rfl)

private theorem physicalLayerCost {N : ℕ} (m : FiniteCornerVertex N →₀ ℕ)
    {a : ℕ → ℕ} (ha : IsCornerCut a) :
    cornerCutLayerCost N (physicalLayerMultiplicity m) a =
      ∑ j : Fin N, (2*j.val+1) * m (finiteCornerCutPoint ha j) := by
  unfold cornerCutLayerCost
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  change (2*j.val+1) * physicalLayerMultiplicity m j.val (a j.val) = _
  rw [physicalLayerMultiplicity_apply m ⟨j,⟨a j.val,ha.1 _⟩⟩]
  rfl

/-- The corner minor activity bound and its equality condition. Every
nonzero coefficient has total degree at least the finite odd-weight
minimum, and at equality its exponents are constant on each layer.
The row and column maps specify the chosen minor. -/
theorem cornerMinor_activity_bound {N : ℕ} (hN : 0 < N) {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing K]
    (row col : ι → Fin N → Bool) (site : FiniteCornerVertex N → Bool → K)
    (edge : FiniteCornerVertex N → FiniteCornerVertex N → Bool → Bool → K)
    (m : FiniteCornerVertex N →₀ ℕ)
    (hm : coeff m (CornerPhysical.cornerMinor hN row col site edge).det ≠ 0) :
    let E := cornerFiniteMinimumWeight (Fintype.card ι) N
    E ≤ (∑ v : FiniteCornerVertex N, m v) ∧
      ((E = ∑ v : FiniteCornerVertex N, m v) →
        ∀ p q : FiniteCornerVertex N,
          cornerGridLayer (finiteCornerVal p) = cornerGridLayer (finiteCornerVal q) → m p = m q) := by
  let E := cornerFiniteMinimumWeight (Fintype.card ι) N
  let w := physicalLayerMultiplicity m
  have hE : ∀ a, IsCornerCut a → E ≤ cornerCutLayerCost N w a := by
    intro a ha
    rw [physicalLayerCost m ha]
    exact CornerPhysical.cornerMinor_cut_cost ha hN row col site edge m hm
  have htotal : cornerLayerTotal N w = ∑ v : FiniteCornerVertex N, m v := physicalLayerTotal m
  refine ⟨by rw [← htotal]; exact le_cornerLayerTotal_of_forall_cut_cost hN w hE, ?_⟩
  intro hEq p q hpq
  have hconst := cornerLayer_const_of_total_eq hN w hE (htotal.trans hEq.symm)
  let u := physicalLayerPosition p
  let v := physicalLayerPosition q
  have hu := hconst u.1.val u.1.isLt u.2.val u.2.isLt
  have hv := hconst v.1.val v.1.isLt v.2.val v.2.isLt
  have huv : u.1.val = v.1.val := hpq
  have he : w u.1.val u.2.val = w v.1.val v.2.val := by
    rw [hu, hv, huv]
  change physicalLayerMultiplicity m u.1.val u.2.val =
    physicalLayerMultiplicity m v.1.val v.2.val at he
  rw [physicalLayerMultiplicity_apply, physicalLayerMultiplicity_apply] at he
  have hpu : physicalLayerVertex u = p := (physicalLayerEquiv N).right_inv p
  have hqv : physicalLayerVertex v = q := (physicalLayerEquiv N).right_inv q
  rwa [hpu, hqv] at he

/-- The full corner matrix C_N indexed by all bottom and left bit strings. -/
noncomputable def cornerMatrix {N : ℕ} {K : Type*} [CommRing K] (hN : 0 < N)
    (site : FiniteCornerVertex N → Bool → K)
    (edge : FiniteCornerVertex N → FiniteCornerVertex N → Bool → Bool → K) :
    Matrix (Fin N → Bool) (Fin N → Bool) (MvPolynomial (FiniteCornerVertex N) K) :=
  CornerPhysical.cornerMinor hN id id site edge

/-- The statement for a submatrix of the full C_N, with arbitrary site and
nearest-neighbor factors and a genuinely nonzero coefficient. -/
theorem cornerMatrix_minor_activity_bound {N : ℕ} (hN : 0 < N) {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing K]
    (row col : ι ↪ (Fin N → Bool)) (site : FiniteCornerVertex N → Bool → K)
    (edge : FiniteCornerVertex N → FiniteCornerVertex N → Bool → Bool → K)
    (m : FiniteCornerVertex N →₀ ℕ)
    (hm : coeff m ((cornerMatrix hN site edge).submatrix row col).det ≠ 0) :
    let E := cornerFiniteMinimumWeight (Fintype.card ι) N
    E ≤ (∑ v : FiniteCornerVertex N, m v) ∧
      ((E = ∑ v : FiniteCornerVertex N, m v) →
        ∀ p q : FiniteCornerVertex N,
          cornerGridLayer (finiteCornerVal p) = cornerGridLayer (finiteCornerVal q) → m p = m q) :=
  cornerMinor_activity_bound hN row col site edge m hm

end IsingInAField
