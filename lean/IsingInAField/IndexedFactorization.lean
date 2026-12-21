import IsingInAField.DisjointPowerset
import IsingInAField.MultivariateActivity

/-! The product factorization on disjoint vertex sets used before taking the
formal logarithm in paper/activity.tex, lemma lem:clusters. -/

open scoped BigOperators

namespace IsingInAField

variable {E V R : Type*} [DecidableEq E] [DecidableEq V] [CommSemiring R]

private theorem indexedCutEdges_union_of_avoids
    (E₁ E₂ : Finset E) (source target : E → V) (S T : Finset V)
    (h₁ : ∀ e ∈ E₁, source e ∉ T ∧ target e ∉ T)
    (h₂ : ∀ e ∈ E₂, source e ∉ S ∧ target e ∉ S) :
    indexedCutEdges (E₁ ∪ E₂) source target (S ∪ T) =
      indexedCutEdges E₁ source target S ∪ indexedCutEdges E₂ source target T := by
  have hc₁ : indexedCutEdges E₁ source target (S ∪ T) = indexedCutEdges E₁ source target S := by
    ext e
    by_cases he : e ∈ E₁
    · simp [indexedCutEdges, he, (h₁ e he).1, (h₁ e he).2]
    · simp [indexedCutEdges, he]
  have hc₂ : indexedCutEdges E₂ source target (S ∪ T) = indexedCutEdges E₂ source target T := by
    ext e
    by_cases he : e ∈ E₂
    · simp [indexedCutEdges, he, (h₂ e he).1, (h₂ e he).2]
    · simp [indexedCutEdges, he]
  unfold indexedCutEdges at *
  rw [Finset.filter_union, hc₁, hc₂]

/-- Separate the activity sum into two factors when neither edge family touches
the free vertices of the other family. Edges to pinned exterior vertices are allowed. -/
theorem indexedActivityPartition_union_disjoint
    (E₁ E₂ : Finset E) (source target : E → V) (q : E → R) (U W : Finset V)
    (hE : Disjoint E₁ E₂) (hV : Disjoint U W)
    (h₁ : ∀ e ∈ E₁, source e ∉ W ∧ target e ∉ W)
    (h₂ : ∀ e ∈ E₂, source e ∉ U ∧ target e ∉ U) (x : V → R) :
    indexedActivityPartition (E₁ ∪ E₂) source target q (U ∪ W) x =
      indexedActivityPartition E₁ source target q U x *
        indexedActivityPartition E₂ source target q W x := by
  unfold indexedActivityPartition
  rw [sum_powerset_union_disjoint U W hV, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
  have hSU : S ⊆ U := Finset.mem_powerset.mp hS
  have hTW : T ⊆ W := Finset.mem_powerset.mp hT
  have hST : Disjoint S T := hV.mono hSU hTW
  have hcutDis :
      Disjoint (indexedCutEdges E₁ source target S) (indexedCutEdges E₂ source target T) :=
    hE.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hw₁ : ∀ e ∈ E₁, source e ∉ T ∧ target e ∉ T := fun e he =>
    ⟨fun h => (h₁ e he).1 (hTW h), fun h => (h₁ e he).2 (hTW h)⟩
  have hw₂ : ∀ e ∈ E₂, source e ∉ S ∧ target e ∉ S := fun e he =>
    ⟨fun h => (h₂ e he).1 (hSU h), fun h => (h₂ e he).2 (hSU h)⟩
  unfold indexedBoundaryWeight
  rw [indexedCutEdges_union_of_avoids E₁ E₂ source target S T hw₁ hw₂,
    Finset.prod_union hcutDis, Finset.prod_union hST]
  ac_rfl

/-- The same disjoint component factorization at the polynomial level. -/
theorem multivariateActivityPolynomial_union_disjoint
    (E₁ E₂ : Finset E) (source target : E → V) (q : E → R) (U W : Finset V)
    (hE : Disjoint E₁ E₂) (hV : Disjoint U W)
    (h₁ : ∀ e ∈ E₁, source e ∉ W ∧ target e ∉ W)
    (h₂ : ∀ e ∈ E₂, source e ∉ U ∧ target e ∉ U) :
    multivariateActivityPolynomial (E₁ ∪ E₂) source target q (U ∪ W) =
      multivariateActivityPolynomial E₁ source target q U *
        multivariateActivityPolynomial E₂ source target q W :=
  indexedActivityPartition_union_disjoint E₁ E₂ source target _ U W hE hV h₁ h₂ _

/-- Restricting the free vertices to two separated sets splits the indexed
polynomial. Each cut still includes bonds to vertices pinned outside both sets. -/
theorem multivariateActivityPolynomial_union_of_no_crossing
    (edges : Finset E) (source target : E → V) (q : E → R) (U W : Finset V)
    (hV : Disjoint U W)
    (hcross : ∀ e ∈ edges,
      ¬ ((source e ∈ U ∧ target e ∈ W) ∨ (source e ∈ W ∧ target e ∈ U))) :
    let E₁ := edges.filter (fun e => source e ∈ U ∨ target e ∈ U)
    multivariateActivityPolynomial edges source target q (U ∪ W) =
      multivariateActivityPolynomial E₁ source target q U *
        multivariateActivityPolynomial (edges \ E₁) source target q W := by
  let E₁ := edges.filter (fun e => source e ∈ U ∨ target e ∈ U)
  let E₂ := edges \ E₁
  have hE : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun _ he₁ he₂ =>
    (Finset.mem_sdiff.mp he₂).2 he₁
  have hu : E₁ ∪ E₂ = edges :=
    Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have h₁ : ∀ e ∈ E₁, source e ∉ W ∧ target e ∉ W := by
    intro e he
    obtain ⟨he, h⟩ := Finset.mem_filter.mp he
    rcases h with hs | ht
    · exact ⟨Finset.disjoint_left.mp hV hs, fun htW => hcross e he (Or.inl ⟨hs, htW⟩)⟩
    · exact ⟨fun hsW => hcross e he (Or.inr ⟨hsW, ht⟩), Finset.disjoint_left.mp hV ht⟩
  have h₂ : ∀ e ∈ E₂, source e ∉ U ∧ target e ∉ U := by
    intro e he
    obtain ⟨he, h⟩ := Finset.mem_sdiff.mp he
    exact ⟨fun hs => h (Finset.mem_filter.mpr ⟨he, Or.inl hs⟩),
      fun ht => h (Finset.mem_filter.mpr ⟨he, Or.inr ht⟩)⟩
  change multivariateActivityPolynomial edges source target q (U ∪ W) =
    multivariateActivityPolynomial E₁ source target q U *
      multivariateActivityPolynomial E₂ source target q W
  calc
    _ = multivariateActivityPolynomial (E₁ ∪ E₂) source target q (U ∪ W) :=
      congrArg (fun es => multivariateActivityPolynomial es source target q (U ∪ W)) hu.symm
    _ = _ := multivariateActivityPolynomial_union_disjoint E₁ E₂ source target q U W hE hV h₁ h₂

end IsingInAField
