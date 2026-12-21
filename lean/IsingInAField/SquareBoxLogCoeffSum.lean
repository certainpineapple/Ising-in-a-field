import IsingInAField.AnchoredMonomialEnumeration
import IsingInAField.TranslationClassLogContribution
import IsingInAField.UniformActivityLog
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace IsingInAField

theorem squareDegreeSupport_nonempty {n : ℕ} (hn : 0 < n)
    {d : LatticeVertex →₀ ℕ} (hd : d.degree = n) : d.support.Nonempty := by
  apply Finsupp.support_nonempty_iff.mpr
  intro h
  rw [h, Finsupp.degree_zero] at hd
  omega

theorem anchoredDegreeMonomials_support_nonempty {n : ℕ} {r : LatticeVertex →₀ ℕ}
    (hr : r ∈ anchoredDegreeMonomials n) : r.support.Nonempty :=
  (mem_anchoredDegreeMonomials.mp hr).2.2.choose

private theorem squareLogEdge_distance {U : Finset LatticeVertex}
    {e : LatticeVertex × LatticeVertex} (he : e ∈ squareEdges U) :
    manhattanDistance e.1 e.2 = 1 := by
  simp only [squareEdges, Finset.mem_union, Finset.mem_image] at he
  obtain ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ := he
  · have hx : u.1 - (u.1 + 1) = -1 := by omega
    simp [manhattanDistance, rightEdge, hx]
  · have hy : u.2 - (u.2 + 1) = -1 := by omega
    simp [manhattanDistance, upEdge, hy]

private theorem squareLog_reachable {U S : Finset LatticeVertex} {u v : LatticeVertex}
    (hu : u ∈ S) (hv : v ∈ S)
    (h : Relation.ReflTransGen (inducedEdgeStep (squareEdges U) Prod.fst Prod.snd S) u v) :
    (squareRegionGraph S).Reachable (⟨u, hu⟩ : ↥S) (⟨v, hv⟩ : ↥S) := by
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail b c _ hstep ih =>
    have hadj : manhattanDistance b c = 1 := by
      obtain ⟨_, _, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
      · exact squareLogEdge_distance he
      · rw [manhattanDistance_symm]
        exact squareLogEdge_distance he
    exact (ih hstep.1).trans (SimpleGraph.Adj.reachable hadj)

variable {K : Type*} [Field K] [CharZero K]

theorem squareLogCoeff_eq_zero_of_not_connected
    (U : Finset LatticeVertex) (q : K) (d : LatticeVertex →₀ ℕ)
    (hd : d.support.Nonempty) (hc : ¬ (squareRegionGraph d.support).Connected) :
    MvPowerSeries.coeff K d (squareActivityLogSeries U q) = 0 := by
  by_contra hz
  apply hc
  obtain ⟨v, hv⟩ := hd
  refine { preconnected := ?_, nonempty := ⟨⟨v, hv⟩⟩ }
  have hconn := connectedAlong_support_of_coeff_formalLogActivity_ne_zero
    (squareEdges U) Prod.fst Prod.snd (fun _ => q) U d hz
  intro a b
  exact squareLog_reachable a.2 b.2 (hconn a a.2 b b.2)

omit [CharZero K] in
private theorem squareUniformActivitySeries_empty (q : K) :
    squareUniformActivitySeries ∅ q = 1 := by
  change (↑(MvPolynomial.rename (fun _ : LatticeVertex => ())
    (multivariateActivityPolynomial (squareEdges ∅) Prod.fst Prod.snd (fun _ => q) ∅)) :
      MvPowerSeries Unit K) = 1
  simp [multivariateActivityPolynomial_eq_sum, indexedBoundaryWeight, indexedCutEdges]

theorem coeff_squareUniformActivityLog_degree_sum
    (q : K) (U : Finset LatticeVertex) (n : ℕ) :
    PowerSeries.coeff K n (formalLog (squareUniformActivitySeries U q)) =
      ∑ d ∈ degreeMonomials U n, MvPowerSeries.coeff K d (squareActivityLogSeries U q) := by
  have h := squareUniformLogRatioCoeff_eq_powerSeries_coeff U U q n
  rw [Finset.sdiff_self, squareUniformActivitySeries_empty, inv_one, mul_one] at h
  rw [← h]
  unfold squareUniformLogRatioCoeff
  rw [squareActivityLogRatio_eq_sub, Finset.sdiff_self]
  have hlog : squareActivityLogSeries ∅ q = 0 := by
    rw [squareActivityLogSeries, squareActivitySeries_eq_internal_bond_sum]
    simp
  rw [hlog, sub_zero]

private theorem squareSupportAnchor_congr (S T : Finset LatticeVertex)
    (hS : S.Nonempty) (hT : T.Nonempty) (h : S = T) :
    squareSupportAnchor S hS = squareSupportAnchor T hT := by
  cases h
  rfl

private theorem squareSupportAnchor_translated_anchored {n : ℕ}
    (r : ↥(anchoredDegreeMonomials n)) (t : LatticeVertex) :
    squareSupportAnchor (squareMultiIndexTranslate t r.1).support
      (support_squareMultiIndexTranslate_nonempty t (anchoredDegreeMonomials_support_nonempty r.2)) =
      t := by
  rw [squareSupportAnchor_multiIndexTranslate,
    (mem_anchoredDegreeMonomials.mp r.2).2.2.choose_spec]
  exact Prod.ext (Int.zero_add _) (Int.zero_add _)

private theorem translate_anchored_pair_injective (n : ℕ) :
    Function.Injective (fun p : Σ _ : ↥(anchoredDegreeMonomials n), LatticeVertex =>
      squareMultiIndexTranslate p.2 p.1.1) := by
  rintro ⟨r, t⟩ ⟨s, u⟩ h
  change squareMultiIndexTranslate t r.1 = squareMultiIndexTranslate u s.1 at h
  have hanchor := squareSupportAnchor_congr _ _
    (support_squareMultiIndexTranslate_nonempty t (anchoredDegreeMonomials_support_nonempty r.2))
    (support_squareMultiIndexTranslate_nonempty u (anchoredDegreeMonomials_support_nonempty s.2))
    (congrArg Finsupp.support h)
  rw [squareSupportAnchor_translated_anchored r t,
    squareSupportAnchor_translated_anchored s u] at hanchor
  subst u
  have hrs : r.1 = s.1 := (Finsupp.domCongr (squareTranslate t)).injective h
  cases Subtype.ext hrs
  rfl

private theorem translate_squareMultiIndexRepresentative (d : LatticeVertex →₀ ℕ)
    (hd : d.support.Nonempty) :
    squareMultiIndexTranslate (squareSupportAnchor d.support hd)
      (squareMultiIndexRepresentative d hd) = d := by
  ext v
  let a := squareSupportAnchor d.support hd
  change d (v.1 - a.1 - -a.1, v.2 - a.2 - -a.2) = d v
  congr 1
  exact Prod.ext (by omega) (by omega)

private noncomputable def connectedSquareBoxDegreeMonomials (L : ℤ) (n : ℕ) :
    Finset (LatticeVertex →₀ ℕ) := by
  classical
  exact (degreeMonomials (squareBox L) n).filter
    fun d => (squareRegionGraph d.support).Connected

private theorem sum_squareBoxLogCoeff_connected (q : K) (L : ℤ) (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ connectedSquareBoxDegreeMonomials L n,
      MvPowerSeries.coeff K d (squareActivityLogSeries (squareBox L) q)) =
    ∑ d ∈ degreeMonomials (squareBox L) n,
      MvPowerSeries.coeff K d (squareActivityLogSeries (squareBox L) q) := by
  classical
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d hd hnot
  apply squareLogCoeff_eq_zero_of_not_connected _ _ _
    (squareDegreeSupport_nonempty hn (mem_degreeMonomials.mp hd).2)
  intro hc
  exact hnot (Finset.mem_filter.mpr ⟨hd, hc⟩)

set_option maxHeartbeats 1000000 in
omit [CharZero K] in
private theorem sum_squareBoxLogCoeff_by_translate
    (q : K) (L : ℤ) (n : ℕ) (hn : 0 < n) :
    (∑ r ∈ (anchoredDegreeMonomials n).attach,
      ∑ t ∈ squareSupportTranslations r.1.support
          (anchoredDegreeMonomials_support_nonempty r.2) L,
        MvPowerSeries.coeff K (squareMultiIndexTranslate t r.1)
          (squareActivityLogSeries (squareBox L) q)) =
    ∑ d ∈ connectedSquareBoxDegreeMonomials L n,
      MvPowerSeries.coeff K d (squareActivityLogSeries (squareBox L) q) := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => squareMultiIndexTranslate p.2 p.1.1)
    ?_ (fun p _ p' _ h => translate_anchored_pair_injective n h) ?_ (fun _ _ => rfl)
  · rintro ⟨r, t⟩ hp
    have hfit := (squareMultiIndexTranslate_support_subset_box_iff
      r.1 (anchoredDegreeMonomials_support_nonempty r.2) L t).mpr
      (Finset.mem_sigma.mp hp).2
    obtain ⟨hdeg, hconn, _⟩ := mem_anchoredDegreeMonomials.mp r.2
    rw [connectedSquareBoxDegreeMonomials, Finset.mem_filter]
    change squareMultiIndexTranslate t r.1 ∈ degreeMonomials (squareBox L) n ∧
      (squareRegionGraph (squareMultiIndexTranslate t r.1).support).Connected
    have hdeg' : (squareMultiIndexTranslate t r.1).degree = n :=
      (degree_squareMultiIndexTranslate t r.1).trans hdeg
    exact ⟨mem_degreeMonomials.mpr ⟨hfit, hdeg'⟩,
      (connected_squareMultiIndexTranslate_iff t r.1).mpr hconn⟩
  · intro d hd
    rw [connectedSquareBoxDegreeMonomials, Finset.mem_filter] at hd
    obtain ⟨hdegree, hconn⟩ := hd
    obtain ⟨hfit, hdeg⟩ := mem_degreeMonomials.mp hdegree
    let hnon := squareDegreeSupport_nonempty hn hdeg
    let r : ↥(anchoredDegreeMonomials n) :=
      ⟨squareMultiIndexRepresentative d hnon,
        squareMultiIndexRepresentative_mem_anchoredDegreeMonomials hnon hdeg hconn⟩
    let t := squareSupportAnchor d.support hnon
    have hrt : squareMultiIndexTranslate t r.1 = d :=
      translate_squareMultiIndexRepresentative d hnon
    refine ⟨⟨r, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, ?_⟩, hrt⟩
    apply (squareMultiIndexTranslate_support_subset_box_iff
      r.1 (anchoredDegreeMonomials_support_nonempty r.2) L t).mp
    rwa [hrt]

/-- The degree-n logarithmic coefficient in the plus box, summed over the
unique anchored representatives and weighted by their exact translation counts. -/
theorem coeff_squareUniformActivityLog_squareBox (q : K) (L : ℤ) (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff K n (formalLog (squareUniformActivitySeries (squareBox L) q)) =
      ∑ r ∈ (anchoredDegreeMonomials n).attach,
        ((squareSupportTranslations r.1.support
          (anchoredDegreeMonomials_support_nonempty r.2) L).card : K) *
          squareSupportLogCoeff q r.1 := by
  rw [coeff_squareUniformActivityLog_degree_sum, ← sum_squareBoxLogCoeff_connected q L n hn,
    ← sum_squareBoxLogCoeff_by_translate q L n hn]
  exact Finset.sum_congr rfl fun r _ =>
    sum_squareSupportTranslations_logCoeff q r.1 (anchoredDegreeMonomials_support_nonempty r.2) L
end IsingInAField
