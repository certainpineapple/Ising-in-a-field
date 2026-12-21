import IsingInAField.SquareLogClusters
import IsingInAField.SquarePathDistance
import IsingInAField.FiniteDiagonalMonomials

/-! Degree-by-degree spatial locality of the uniform-activity logarithmic ratio. -/

open scoped BigOperators

namespace IsingInAField

variable {K : Type*} [Field K] [CharZero K]

private theorem squareEdge_distance {U : Finset LatticeVertex}
    {e : LatticeVertex × LatticeVertex} (he : e ∈ squareEdges U) :
    manhattanDistance e.1 e.2 = 1 := by
  simp only [squareEdges, Finset.mem_union, Finset.mem_image] at he
  obtain ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ := he
  · have hx : u.1 - (u.1 + 1) = -1 := by omega
    simp [manhattanDistance, rightEdge, hx]
  · have hy : u.2 - (u.2 + 1) = -1 := by omega
    simp [manhattanDistance, upEdge, hy]

private theorem inducedEdgeStep_distance {U S : Finset LatticeVertex} {u v : LatticeVertex}
    (h : inducedEdgeStep (squareEdges U) Prod.fst Prod.snd S u v) :
    manhattanDistance u v = 1 := by
  obtain ⟨_, _, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact squareEdge_distance he
  · rw [manhattanDistance_symm]
    exact squareEdge_distance he

private theorem squareRegion_reachable {U S : Finset LatticeVertex} {u v : LatticeVertex}
    (hu : u ∈ S)
    (h : Relation.ReflTransGen (inducedEdgeStep (squareEdges U) Prod.fst Prod.snd S) u v)
    (hv : v ∈ S) :
    (squareRegionGraph S).Reachable (⟨u, hu⟩ : ↥S) (⟨v, hv⟩ : ↥S) := by
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail _ hstep ih =>
      exact (ih hstep.1).trans (SimpleGraph.Adj.reachable (inducedEdgeStep_distance hstep))

/-- The vertices of U within Manhattan distance r of at least one pinned vertex. -/
def latticeNeighborhood (U A : Finset LatticeVertex) (r : ℕ) : Finset LatticeVertex :=
  U.filter fun v => ∃ a ∈ A, manhattanDistance v a ≤ r

theorem support_subset_latticeNeighborhood_of_coeff_logRatio_ne_zero
    (U A : Finset LatticeVertex) (q : K) (d : LatticeVertex →₀ ℕ)
    (hn : MvPowerSeries.coeff K d (squareActivityLogRatio U A q) ≠ 0) :
    d.support ⊆ latticeNeighborhood U A (d.degree - 1) := by
  have hmeet : ¬ Disjoint d.support A := fun h =>
    hn (coeff_squareActivityLogRatio_eq_zero_of_disjoint U A q d h)
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨a, ha, haA⟩ := hmeet
  have hoff : d.support ⊆ U := by
    by_contra hs
    apply hn
    rw [squareActivityLogRatio_eq_sub, map_sub, coeff_squareActivityLog_eq_zero_off U q d hs,
      coeff_squareActivityLog_eq_zero_off (U \ A) q d
        (fun h => hs (h.trans Finset.sdiff_subset)), sub_zero]
  have hdenom : ¬d.support ⊆ U \ A := fun h => (Finset.mem_sdiff.mp (h ha)).2 haA
  rw [squareActivityLogRatio_eq_sub, map_sub,
    coeff_squareActivityLog_eq_zero_off (U \ A) q d hdenom, sub_zero] at hn
  have hconn :=
    connectedAlong_support_of_coeff_formalLogActivity_ne_zero
      (squareEdges U) Prod.fst Prod.snd (fun _ => q) U d hn
  have hcard : d.support.card ≤ d.degree := by
    classical
    change d.support.card ≤ ∑ v ∈ d.support, d v
    calc
      d.support.card = ∑ _v ∈ d.support, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ d.support, d v :=
        Finset.sum_le_sum (fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
  intro v hv
  have hdist := manhattanDistance_le_card_sub_one_of_reachable d.support
    (squareRegion_reachable hv (hconn v hv a ha) ha)
  exact Finset.mem_filter.mpr ⟨hoff hv, a, haA, hdist.trans (Nat.sub_le_sub_right hcard 1)⟩

private theorem coeff_squareActivityLogRatio_eq_restrict
    {U W : Finset LatticeVertex} (A : Finset LatticeVertex) (hWU : W ⊆ U)
    (q : K) (d : LatticeVertex →₀ ℕ) (hd : d.support ⊆ W) :
    MvPowerSeries.coeff K d (squareActivityLogRatio U A q) =
      MvPowerSeries.coeff K d (squareActivityLogRatio W A q) := by
  rw [squareActivityLogRatio_eq_sub, squareActivityLogRatio_eq_sub, map_sub, map_sub,
    coeff_squareActivityLog_eq_restrict hWU q d hd]
  by_cases hs : d.support ⊆ W \ A
  · exact congrArg (_ - ·) (coeff_squareActivityLog_eq_restrict
      (Finset.sdiff_subset_sdiff hWU (Finset.Subset.refl A)) q d hs)
  · have ht : ¬ d.support ⊆ U \ A := fun h => hs fun _ hv =>
      Finset.mem_sdiff.mpr ⟨hd hv, (Finset.mem_sdiff.mp (h hv)).2⟩
    rw [coeff_squareActivityLog_eq_zero_off _ q d ht, coeff_squareActivityLog_eq_zero_off _ q d hs]

/-- The coefficient of uniform activity to degree n, obtained by setting every
site activity to the same formal variable and collecting terms of total degree n. -/
noncomputable def squareUniformLogRatioCoeff
    (U A : Finset LatticeVertex) (q : K) (n : ℕ) : K :=
  ∑ d ∈ degreeMonomials U n, MvPowerSeries.coeff K d (squareActivityLogRatio U A q)

/-- The degree-n coefficient of the uniform-activity logarithm for pinning A is
determined by the region at distance at most n − 1 from A. -/
theorem squareUniformLogRatioCoeff_eq_latticeNeighborhood
    (U A : Finset LatticeVertex) (q : K) (n : ℕ) :
    squareUniformLogRatioCoeff U A q n =
      squareUniformLogRatioCoeff (latticeNeighborhood U A (n - 1)) A q n := by
  let W := latticeNeighborhood U A (n - 1)
  have hWU : W ⊆ U := Finset.filter_subset _ _
  have hsub : degreeMonomials W n ⊆ degreeMonomials U n := by
    intro d hd
    obtain ⟨hs, hdeg⟩ := mem_degreeMonomials.mp hd
    exact mem_degreeMonomials.mpr ⟨hs.trans hWU, hdeg⟩
  unfold squareUniformLogRatioCoeff
  change (∑ d ∈ degreeMonomials U n, _) = ∑ d ∈ degreeMonomials W n, _
  calc
    _ = ∑ d ∈ degreeMonomials W n, MvPowerSeries.coeff K d (squareActivityLogRatio U A q) := by
      symm
      apply Finset.sum_subset hsub
      intro d hd hout
      by_contra hn
      have hs := support_subset_latticeNeighborhood_of_coeff_logRatio_ne_zero U A q d hn
      rw [(mem_degreeMonomials.mp hd).2] at hs
      exact hout (mem_degreeMonomials.mpr ⟨hs, (mem_degreeMonomials.mp hd).2⟩)
    _ = _ := Finset.sum_congr rfl fun d hd =>
      coeff_squareActivityLogRatio_eq_restrict A hWU q d (mem_degreeMonomials.mp hd).1

end IsingInAField
