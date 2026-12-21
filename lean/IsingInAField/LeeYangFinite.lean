import IsingInAField.IndexedEmbedding
import IsingInAField.IndexedPinning
import IsingInAField.LeeYangDisjoint
import IsingInAField.LeeYangPorts
import IsingInAField.Reciprocity
import IsingInAField.SquareActivity

/-!
Finite-volume disk nonvanishing via the manuscript's bond-product and
successive-contraction argument. See lemma lem:disk in paper/activity.tex.
-/

namespace IsingInAField

variable {E V R : Type*} [DecidableEq V]

/-- Endpoint maps that agree on the supplied edge IDs give the same activity sum. -/
theorem indexedActivityPartition_congr_endpoints [CommSemiring R]
    (edges : Finset E) {source target source' target' : E → V}
    (hs : ∀ e ∈ edges, source e = source' e) (ht : ∀ e ∈ edges, target e = target' e)
    (q : E → R) (U : Finset V) (x : V → R) :
    indexedActivityPartition edges source target q U x =
      indexedActivityPartition edges source' target' q U x := by
  unfold indexedActivityPartition
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  unfold indexedBoundaryWeight
  congr 1
  ext e
  by_cases he : e ∈ edges
  · simp [indexedCutEdges, he, hs e he, ht e he]
  · simp [indexedCutEdges, he]

private theorem indexedDiskStable_finite_of_endpoints_mem [DecidableEq E]
    (edges : Finset E) (source target : E → V) (q : E → ℝ)
    (hq : ∀ e ∈ edges, 0 ≤ q e ∧ q e ≤ 1) (U : Finset V)
    (hs : ∀ e ∈ edges, source e ∈ U) (ht : ∀ e ∈ edges, target e ∈ U) :
    IndexedDiskStable edges source target (fun e => (q e : ℂ)) U := by
  let separate : Finset (E × Bool) := edges.product Finset.univ
  let original (p : E × Bool) : V := if p.2 then target p.1 else source p.1
  let src (e : E) : E × Bool := (e, false)
  let dst (e : E) : E × Bool := (e, true)
  have hregion : portRegion U separate = incidenceRegion U edges := by
    ext v
    rcases v with v | ⟨e, b⟩
    · simp
    · simp [separate]
  have hOriginal : ∀ p ∈ separate, original p ∈ U := by
    intro p hp
    rcases p with ⟨e, b⟩
    have he : e ∈ edges := (Finset.mem_product.mp hp).1
    cases b <;> simp [original, hs e he, ht e he]
  have hFirst : IndexedDiskStable edges (portVertex original separate ∘ src)
      (portVertex original separate ∘ dst) (fun e => (q e : ℂ))
      (portRegion U separate) := by
    have hsrc : ∀ e ∈ edges, (portVertex original separate ∘ src) e = incidenceSource e := by
      intro e he
      have h : src e ∈ separate := Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩
      exact if_pos h
    have hdst : ∀ e ∈ edges, (portVertex original separate ∘ dst) e = incidenceTarget e := by
      intro e he
      have h : dst e ∈ separate := Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩
      exact if_pos h
    rw [hregion]
    intro x hx
    rw [indexedActivityPartition_congr_endpoints edges hsrc hdst]
    exact indexedDiskStable_incidence U edges q hq x hx
  have hContracted := indexedDiskStable_contract_ports edges src dst
    (fun e => (q e : ℂ)) original U separate hOriginal hFirst
  intro x hx
  let i : V ↪ V ⊕ E × Bool := ⟨Sum.inl, Sum.inl_injective⟩
  let y : V ⊕ E × Bool → ℂ := Sum.elim x (fun _ => 0)
  have hy : ∀ v ∈ U.map i, ‖y v‖ < 1 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact hx w hw
  have hn := hContracted y hy
  change indexedActivityPartition edges (i ∘ source) (i ∘ target)
      (fun e => (q e : ℂ)) (U.map i) y ≠ 0 at hn
  rw [indexedActivityPartition_map] at hn
  exact hn

/-- Disk nonvanishing for the activity polynomial of a finite indexed graph.
Vertices outside the finite region can carry pinned plus spins, retaining all
edges incident to the region. -/
theorem indexedDiskStable_finite [DecidableEq E]
    (edges : Finset E) (source target : E → V) (q : E → ℝ)
    (hq : ∀ e ∈ edges, 0 ≤ q e ∧ q e ≤ 1) (U : Finset V) :
    IndexedDiskStable edges source target (fun e => (q e : ℂ)) U := by
  let W := U ∪ edges.image source ∪ edges.image target
  have hUW : U ⊆ W := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hsource : ∀ e ∈ edges, source e ∈ W := fun e he =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem source he))
  have htarget : ∀ e ∈ edges, target e ∈ W := fun e he =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem target he)
  have hW := indexedDiskStable_finite_of_endpoints_mem edges source target q hq W hsource htarget
  intro x hx
  have h := hW (fun v => if v ∈ U then x v else 0) (by
    intro v _
    by_cases hv : v ∈ U
    · simpa [hv] using hx v hv
    · simp [hv])
  rwa [indexedActivityPartition_pin_outside edges source target _ W U hUW] at h

/-- Free and periodic finite graphs have no zero in the activity polydisk. -/
theorem activityPartition_ne_zero_of_unit_disk [Fintype V]
    (edges : Finset (V × V)) (q : V × V → ℝ)
    (hq : ∀ e ∈ edges, 0 ≤ q e ∧ q e ≤ 1)
    (x : V → ℂ) (hx : ∀ v, ‖x v‖ < 1) :
    activityPartition edges (fun e => (q e : ℂ)) x ≠ 0 := by
  rw [← indexedActivityPartition_univ_eq_activityPartition]
  exact indexedDiskStable_finite edges Prod.fst Prod.snd q hq Finset.univ x (fun v _ => hx v)

/-- All equal-activity zeros on a free or periodic finite graph are on the unit circle. -/
theorem activityPolynomial_root_norm_eq_one [Fintype V]
    (edges : Finset (V × V)) (q : V × V → ℝ)
    (hq : ∀ e ∈ edges, 0 ≤ q e ∧ q e ≤ 1)
    {x : ℂ} (hroot : (activityPolynomial edges (fun e => (q e : ℂ))).eval x = 0) :
    ‖x‖ = 1 := by
  refine activityPolynomial_root_norm_eq_one_of_noZero ?_ hroot
  intro z hz
  have h := activityPartition_ne_zero_of_unit_disk edges q hq (fun _ => z) (fun _ => hz)
  simpa only [activityPolynomial_eq_sum, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, activityPartition,
    Finset.prod_const] using h

/-- Plus boundary on a finite square-lattice region obeys the same disk bound. -/
theorem squareActivityPartition_ne_zero_of_unit_disk
    (U : Finset LatticeVertex) (K : ℝ) (hK : 0 ≤ K)
    (x : LatticeVertex → ℂ) (hx : ∀ v ∈ U, ‖x v‖ < 1) :
    squareActivityPartition U (Real.exp (-2 * K) : ℂ) x ≠ 0 := by
  have hq : 0 ≤ Real.exp (-2 * K) ∧ Real.exp (-2 * K) ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  exact indexedDiskStable_finite (squareEdges U) Prod.fst Prod.snd
    (fun _ => Real.exp (-2 * K)) (fun _ _ => hq) U x hx

end IsingInAField
