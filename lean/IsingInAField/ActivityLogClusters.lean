import IsingInAField.ActivitySeries
import IsingInAField.FormalLogRestriction
import IsingInAField.IndexedFactorization
import IsingInAField.SquarePinning

/-! The support statements for the logarithmic activity coefficients in
lemma lem:clusters of paper/activity.tex. -/

namespace IsingInAField

variable {E V K : Type*} [DecidableEq V] [Field K] [CharZero K]

/-- A logarithmic coefficient is unchanged on pinning all sites outside a set
containing its support. -/
theorem coeff_formalLogActivity_eq_restrict (edges : Finset E) (source target : E → V)
    (q : E → K) (U W : Finset V) (hWU : W ⊆ U) (d : V →₀ ℕ) (hd : d.support ⊆ W) :
    MvPowerSeries.coeff K d (formalLog (indexedActivitySeries edges source target q U)) =
      MvPowerSeries.coeff K d (formalLog (indexedActivitySeries edges source target q W)) := by
  have h := restrictSeries_formalLog W (indexedActivitySeries edges source target q U) (by simp)
  rw [restrictSeries_indexedActivitySeries edges source target q U W hWU] at h
  have he := congrArg (MvPowerSeries.coeff K d) h
  rwa [coeff_restrictSeries, if_pos hd] at he

theorem coeff_formalLogActivity_eq_zero_off (edges : Finset E) (source target : E → V)
    (q : E → K) (U : Finset V) (d : V →₀ ℕ) (hd : ¬ d.support ⊆ U) :
    MvPowerSeries.coeff K d (formalLog (indexedActivitySeries edges source target q U)) = 0 :=
  coeff_formalLog_eq_zero_off_support U _ (by simp)
    (restrictSeries_indexedActivitySeries edges source target q U U Finset.Subset.rfl) hd

variable [DecidableEq E]

/-- The activity series inherits the polynomial factorization over disconnected pieces. -/
theorem indexedActivitySeries_union_of_no_crossing
    (edges : Finset E) (source target : E → V) (q : E → K) (U W : Finset V)
    (hV : Disjoint U W)
    (hcross : ∀ e ∈ edges,
      ¬ ((source e ∈ U ∧ target e ∈ W) ∨ (source e ∈ W ∧ target e ∈ U))) :
    let E₁ := edges.filter (fun e => source e ∈ U ∨ target e ∈ U)
    indexedActivitySeries edges source target q (U ∪ W) =
      indexedActivitySeries E₁ source target q U * indexedActivitySeries (edges \ E₁) source target q W := by
  simpa only [indexedActivitySeries, MvPolynomial.coe_mul] using congrArg
    (fun p : MvPolynomial V K => (p : MvPowerSeries V K))
    (multivariateActivityPolynomial_union_of_no_crossing edges source target q U W hV hcross)

/-- Taking the formal logarithm eliminates coefficients that use variables
from both of two separated sets. -/
theorem coeff_formalLogActivity_eq_zero_of_mixed
    (edges : Finset E) (source target : E → V) (q : E → K) (U W : Finset V)
    (hV : Disjoint U W)
    (hcross : ∀ e ∈ edges,
      ¬ ((source e ∈ U ∧ target e ∈ W) ∨ (source e ∈ W ∧ target e ∈ U)))
    (d : V →₀ ℕ) (hdU : ¬d.support ⊆ U) (hdW : ¬d.support ⊆ W) :
    MvPowerSeries.coeff K d (formalLog (indexedActivitySeries edges source target q (U ∪ W))) = 0 := by
  let E₁ := edges.filter (fun e => source e ∈ U ∨ target e ∈ U)
  have hfact : indexedActivitySeries edges source target q (U ∪ W) =
      indexedActivitySeries E₁ source target q U * indexedActivitySeries (edges \ E₁) source target q W :=
    indexedActivitySeries_union_of_no_crossing edges source target q U W hV hcross
  rw [hfact, formalLog_mul _ _ (by simp) (by simp), map_add,
    coeff_formalLogActivity_eq_zero_off E₁ source target q U d hdU,
    coeff_formalLogActivity_eq_zero_off (edges \ E₁) source target q W d hdW, add_zero]

/-- Adjacency using the induced bonds. Edges are supplied once, in either orientation. -/
def inducedEdgeStep (edges : Finset E) (source target : E → V) (S : Finset V) (u v : V) : Prop :=
  u ∈ S ∧ v ∈ S ∧ ∃ e ∈ edges,
    (source e = u ∧ target e = v) ∨ (source e = v ∧ target e = u)

/-- Connectivity on the specified support, using only steps internal to it. -/
def connectedAlong (edges : Finset E) (source target : E → V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (inducedEdgeStep edges source target S) u v

/-- A nonzero logarithmic coefficient has connected support. -/
theorem connectedAlong_support_of_coeff_formalLogActivity_ne_zero
    (edges : Finset E) (source target : E → V) (q : E → K) (U : Finset V) (d : V →₀ ℕ)
    (hn : MvPowerSeries.coeff K d (formalLog (indexedActivitySeries edges source target q U)) ≠ 0) :
    connectedAlong edges source target d.support := by
  classical
  have hdU : d.support ⊆ U := by
    by_contra h
    exact hn (coeff_formalLogActivity_eq_zero_off edges source target q U d h)
  intro u hu v hv
  by_contra hnot
  let S := d.support
  let reach := Relation.ReflTransGen (inducedEdgeStep edges source target S)
  let A := S.filter (reach u)
  let B := S \ A
  have hA : A ⊆ S := Finset.filter_subset _ _
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
  have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hv, fun h => hnot (Finset.mem_filter.mp h).2⟩
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.mem_sdiff.mp hb).2 ha
  have hUnion : A ∪ B = S := Finset.union_sdiff_of_subset hA
  have hdA : ¬d.support ⊆ A := fun h => (Finset.disjoint_left.mp hdis) (h hv) hvB
  have hdB : ¬d.support ⊆ B := fun h => (Finset.disjoint_left.mp hdis) huA (h hu)
  have hcross : ∀ e ∈ edges,
      ¬ ((source e ∈ A ∧ target e ∈ B) ∨ (source e ∈ B ∧ target e ∈ A)) := by
    intro e he hc
    rcases hc with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · obtain ⟨hsS, hsReach⟩ := Finset.mem_filter.mp hs
      obtain ⟨htS, htNot⟩ := Finset.mem_sdiff.mp ht
      have hstep : inducedEdgeStep edges source target S (source e) (target e) :=
        ⟨hsS, htS, e, he, Or.inl ⟨rfl, rfl⟩⟩
      exact htNot (Finset.mem_filter.mpr ⟨htS, hsReach.tail hstep⟩)
    · obtain ⟨htS, htReach⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsS, hsNot⟩ := Finset.mem_sdiff.mp hs
      have hstep : inducedEdgeStep edges source target S (target e) (source e) :=
        ⟨htS, hsS, e, he, Or.inr ⟨rfl, rfl⟩⟩
      exact hsNot (Finset.mem_filter.mpr ⟨hsS, htReach.tail hstep⟩)
  apply hn
  rw [coeff_formalLogActivity_eq_restrict edges source target q U S hdU d Finset.Subset.rfl,
    ← hUnion]
  exact coeff_formalLogActivity_eq_zero_of_mixed edges source target q A B hdis hcross d hdA hdB

end IsingInAField
