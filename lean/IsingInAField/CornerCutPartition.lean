import IsingInAField.CornerCutCost

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField

namespace CornerSeparated

variable {N : ℕ} {L R ι K : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [CommRing K]

abbrev Vertex (N : ℕ) (L R : Type*) := Fin N ⊕ (L ⊕ R)

private def mergeSpin (c : Fin N → Bool) (l : L → Bool) (r : R → Bool) :
    Vertex N L R → Bool :=
  Sum.elim c (Sum.elim l r)

private def spinEquiv : (Vertex N L R → Bool) ≃ (Fin N → Bool) × ((L → Bool) × (R → Bool)) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem spinEquiv_symm (c : Fin N → Bool) (l : L → Bool) (r : R → Bool) :
    (spinEquiv (N := N) (L := L) (R := R)).symm (c,l,r) = mergeSpin c l r := by
  funext v
  rcases v with v | (v | v) <;> rfl

/-- The left copy of the occupied cut sites and left interior in the
common vertex set. -/
def leftVertex : Fin N ⊕ L → Vertex N L R :=
  Sum.elim Sum.inl (fun v => Sum.inr (Sum.inl v))

/-- The right copy of the occupied cut sites and right interior in the
common vertex set. -/
def rightVertex : Fin N ⊕ R → Vertex N L R :=
  Sum.elim Sum.inl (fun v => Sum.inr (Sum.inr v))

/-- Configuration data for the two separated sides. Every edge incident
to a non-cut vertex is assigned to its side. Cut-cut edges can be assigned
to either side. Compatibility data encode the boundary-bit constraints
with the cut bits shared by the two sides. -/
structure Data (N : ℕ) (L R ι K : Type*) where
  site : Vertex N L R → Bool → K
  edgeLeft : Finset ((Fin N ⊕ L) × (Fin N ⊕ L))
  edgeRight : Finset ((Fin N ⊕ R) × (Fin N ⊕ R))
  edge : Vertex N L R → Vertex N L R → Bool → Bool → K
  rowOK : ι → (Fin N ⊕ L → Bool) → Bool
  colOK : ι → (Fin N ⊕ R → Bool) → Bool

noncomputable def siteActivity {V : Type*} (v : V) (n : K) (s : Bool) : MvPolynomial V K :=
  C n * (X v)^(if s then 1 else 0)

noncomputable def leftEdgeWeight (d : Data N L R ι K) (s : Fin N ⊕ L → Bool) : K :=
  ∏ e ∈ d.edgeLeft, d.edge (leftVertex e.1) (leftVertex e.2) (s e.1) (s e.2)

noncomputable def rightEdgeWeight (d : Data N L R ι K) (s : Fin N ⊕ R → Bool) : K :=
  ∏ e ∈ d.edgeRight, d.edge (rightVertex e.1) (rightVertex e.2) (s e.1) (s e.2)

def rowIndicator (d : Data N L R ι K) (i : ι) (s : Fin N ⊕ L → Bool) : K :=
  if d.rowOK i s then 1 else 0

def colIndicator (d : Data N L R ι K) (j : ι) (s : Fin N ⊕ R → Bool) : K :=
  if d.colOK j s then 1 else 0

/-- The actual finite partition sum, with independent activity variables
and arbitrary site and edge weights, on a corner split by a cut. -/
noncomputable def partitionMatrix (d : Data N L R ι K) :
    Matrix ι ι (MvPolynomial (Vertex N L R) K) :=
  Matrix.of fun i j => ∑ σ : Vertex N L R → Bool,
    C (rowIndicator d i (σ ∘ leftVertex) * colIndicator d j (σ ∘ rightVertex) *
      leftEdgeWeight d (σ ∘ leftVertex) * rightEdgeWeight d (σ ∘ rightVertex)) *
      ∏ v : Vertex N L R, siteActivity v (d.site v (σ v)) (σ v)

private noncomputable def leftFactor (d : Data N L R ι K) :
    Matrix ι (Fin N → Bool) (MvPolynomial (L ⊕ R) K) :=
  Matrix.of fun i c =>
    C (∏ v : Fin N, d.site (Sum.inl v) (c v)) *
      ∑ l : L → Bool,
        C (rowIndicator d i (Sum.elim c l) * leftEdgeWeight d (Sum.elim c l)) *
          ∏ v : L, siteActivity (Sum.inl v) (d.site (Sum.inr (Sum.inl v)) (l v)) (l v)

private noncomputable def rightFactor (d : Data N L R ι K) :
    Matrix (Fin N → Bool) ι (MvPolynomial (L ⊕ R) K) :=
  Matrix.of fun c j =>
    ∑ r : R → Bool,
      C (colIndicator d j (Sum.elim c r) * rightEdgeWeight d (Sum.elim c r)) *
        ∏ v : R, siteActivity (Sum.inr v) (d.site (Sum.inr (Sum.inr v)) (r v)) (r v)

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem cornerCutBitExponent_mapDomain (c : Fin N → Bool) :
    (cornerCutBitExponent c).mapDomain
      (Sum.inl : Fin N → Vertex N L R) =
        ∑ v : Fin N, Finsupp.single (Sum.inl v) (if c v then 1 else 0) := by
  simp [cornerCutBitExponent, Finsupp.mapDomain_finset_sum]

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem cutActivities_product (d : Data N L R ι K) (c : Fin N → Bool) :
    (∏ v : Fin N, siteActivity (Sum.inl v : Vertex N L R) (d.site (Sum.inl v) (c v)) (c v)) =
      C (∏ v : Fin N, d.site (Sum.inl v) (c v)) *
        monomial ((cornerCutBitExponent c).mapDomain Sum.inl) 1 := by
  simp only [siteActivity, Finset.prod_mul_distrib, map_prod, cornerCutBitExponent_mapDomain, monomial_sum_one]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  cases h : c v <;> simp [h, X]

/-- Conditioning on the actual cut bits separates the partition sum,
including the row and column equality constraints, and gives the diagonal
middle matrix of occupied cut monomials. -/
theorem partitionMatrix_eq_cutFactoredMatrix (d : Data N L R ι K) :
    partitionMatrix d = cutFactoredMatrix (leftFactor d) (rightFactor d) cornerCutBitExponent := by
  classical
  apply Matrix.ext
  intro i j
  unfold partitionMatrix cutFactoredMatrix
  simp only [Matrix.of_apply]
  rw [← (spinEquiv (N := N) (L := L) (R := R)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, spinEquiv_symm, leftFactor, rightFactor, Matrix.of_apply,
    map_mul, map_sum, rename_C, map_prod, siteActivity]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  have hleft : mergeSpin c l r ∘ leftVertex = Sum.elim c l := by
    funext a
    cases a <;> rfl
  have hright : mergeSpin c l r ∘ rightVertex = Sum.elim c r := by
    funext a
    cases a <;> rfl
  rw [hleft, hright, Fintype.prod_sum_type, Fintype.prod_sum_type]
  change _ = _
  simp only [mergeSpin, Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, rename_X]
  rw [show (∏ v : Fin N, C (d.site (Sum.inl v) (c v)) *
       X (Sum.inl v : Vertex N L R) ^ (if c v then 1 else 0)) = _ from cutActivities_product d c]
  rw [map_prod]
  ring

/-- Weighted cut cost for a nonzero coefficient of the determinant of the
actual separated partition sum. -/
theorem partitionMatrix_cut_cost [Fintype ι] [DecidableEq ι]
    (d : Data N L R ι K) (m : Vertex N L R →₀ ℕ)
    (hm : coeff m (partitionMatrix d).det ≠ 0) :
    cornerFiniteMinimumWeight (Fintype.card ι) N ≤
      ∑ j : Fin N, (2*j.val+1) * m (Sum.inl j) := by
  rw [partitionMatrix_eq_cutFactoredMatrix] at hm
  exact cornerCutCost_of_factored_det_coeff_ne_zero _ _ m hm

end CornerSeparated
end IsingInAField
