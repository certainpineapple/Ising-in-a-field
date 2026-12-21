import IsingInAField.CornerCutPartition
import IsingInAField.CornerCutFiniteGeometry

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerPhysical

variable {N : ℕ} {a : ℕ → ℕ} {ι K : Type*} [CommRing K]

abbrev V (N : ℕ) := FiniteCornerVertex N
abbrev Split (N : ℕ) (a : ℕ → ℕ) := CornerSeparated.Vertex N (finiteCornerLower N a) (finiteCornerUpper N a)

def IsEdge (e : V N × V N) : Prop := CornerGridStep (finiteCornerVal e.1) (finiteCornerVal e.2)

noncomputable def edges (N : ℕ) : Finset (V N × V N) := by
  classical exact Finset.univ.filter IsEdge

private def leftEmbedding (ha : IsCornerCut a) : Fin N ⊕ finiteCornerLower N a ↪ V N :=
  ⟨fun x => (finiteCornerCutSplit (N := N) ha).symm (CornerSeparated.leftVertex x), by
    intro x y he
    have h := (finiteCornerCutSplit (N := N) ha).symm.injective he
    cases x <;> cases y <;> simp_all [CornerSeparated.leftVertex]⟩

private def rightEmbedding (ha : IsCornerCut a) : Fin N ⊕ finiteCornerUpper N a ↪ V N :=
  ⟨fun x => (finiteCornerCutSplit (N := N) ha).symm (CornerSeparated.rightVertex x), by
    intro x y he
    have h := (finiteCornerCutSplit (N := N) ha).symm.injective he
    cases x <;> cases y <;> simp_all [CornerSeparated.rightVertex]⟩

private theorem leftEmbedding_ne_upper (ha : IsCornerCut a) (x : Fin N ⊕ finiteCornerLower N a)
    (q : finiteCornerUpper N a) :
    leftEmbedding (N := N) ha x ≠ rightEmbedding (N := N) ha (Sum.inr q) := by
  intro h
  have h' : CornerSeparated.leftVertex x = CornerSeparated.rightVertex (Sum.inr q) :=
    (finiteCornerCutSplit (N := N) ha).symm.injective h
  cases x <;> simp [CornerSeparated.leftVertex, CornerSeparated.rightVertex] at h'

private def HasUpper (e : (Fin N ⊕ finiteCornerUpper N a) × (Fin N ⊕ finiteCornerUpper N a)) : Prop :=
  (∃ q, e.1 = Sum.inr q) ∨ ∃ q, e.2 = Sum.inr q

private noncomputable def leftEdges (ha : IsCornerCut a) :
    Finset ((Fin N ⊕ finiteCornerLower N a) × (Fin N ⊕ finiteCornerLower N a)) := by
  classical exact Finset.univ.filter (fun e => IsEdge ((leftEmbedding (N := N) ha).prodMap (leftEmbedding (N := N) ha) e))

private noncomputable def rightEdges (ha : IsCornerCut a) :
    Finset ((Fin N ⊕ finiteCornerUpper N a) × (Fin N ⊕ finiteCornerUpper N a)) := by
  classical
  exact Finset.univ.filter (fun e => IsEdge ((rightEmbedding (N := N) ha).prodMap (rightEmbedding (N := N) ha) e) ∧ HasUpper e)

private theorem left_right_edges_disjoint (ha : IsCornerCut a) :
    Disjoint ((leftEdges (N := N) ha).map ((leftEmbedding (N := N) ha).prodMap (leftEmbedding (N := N) ha)))
      ((rightEdges (N := N) ha).map ((rightEmbedding (N := N) ha).prodMap (rightEmbedding (N := N) ha))) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e heL heR
  obtain ⟨eL,_,rfl⟩ := Finset.mem_map.mp heL
  obtain ⟨eR,hr,he⟩ := Finset.mem_map.mp heR
  have hu := (Finset.mem_filter.mp hr).2.2
  rcases hu with ⟨v,hv⟩ | ⟨v,hv⟩
  · have he' : rightEmbedding (N := N) ha eR.1 = leftEmbedding (N := N) ha eL.1 := congrArg Prod.fst he
    rw [hv] at he'
    exact leftEmbedding_ne_upper ha _ v he'.symm
  · have he' : rightEmbedding (N := N) ha eR.2 = leftEmbedding (N := N) ha eL.2 := congrArg Prod.snd he
    rw [hv] at he'
    exact leftEmbedding_ne_upper ha _ v he'.symm

private theorem finiteCorner_edges_partition (ha : IsCornerCut a) :
    edges N = ((leftEdges (N := N) ha).map ((leftEmbedding (N := N) ha).prodMap (leftEmbedding (N := N) ha))) ∪
      ((rightEdges (N := N) ha).map ((rightEmbedding (N := N) ha).prodMap (rightEmbedding (N := N) ha))) := by
  classical
  ext e
  constructor
  · intro he
    have hE : IsEdge e := (Finset.mem_filter.mp he).2
    let T := finiteCornerCutSplit (N := N) ha
    have hL {x y : Fin N ⊕ finiteCornerLower N a}
        (hx : T e.1 = CornerSeparated.leftVertex x) (hy : T e.2 = CornerSeparated.leftVertex y) :
        e ∈ (leftEdges (N := N) ha).map ((leftEmbedding (N := N) ha).prodMap (leftEmbedding (N := N) ha)) := by
      have hl : (leftEmbedding (N := N) ha).prodMap (leftEmbedding (N := N) ha) (x,y) = e := by
        apply Prod.ext <;> change T.symm _ = _
        · simp [← hx]
        · simp [← hy]
      exact Finset.mem_map.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.symm ▸ hE⟩, hl⟩
    have hR {x y : Fin N ⊕ finiteCornerUpper N a}
        (hx : T e.1 = CornerSeparated.rightVertex x) (hy : T e.2 = CornerSeparated.rightVertex y)
        (hu : HasUpper (x,y)) :
        e ∈ (rightEdges (N := N) ha).map ((rightEmbedding (N := N) ha).prodMap (rightEmbedding (N := N) ha)) := by
      have hr : (rightEmbedding (N := N) ha).prodMap (rightEmbedding (N := N) ha) (x,y) = e := by
        apply Prod.ext <;> change T.symm _ = _
        · simp [← hx]
        · simp [← hy]
      exact Finset.mem_map.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm ▸ hE, hu⟩, hr⟩
    have hNo (x : finiteCornerLower N a) (y : finiteCornerUpper N a)
        (hx : T e.1 = Sum.inr (Sum.inl x)) (hy : T e.2 = Sum.inr (Sum.inr y)) : False := by
      have hx' : e.1 = x.val := by rw [← T.symm_apply_apply e.1, hx]; rfl
      have hy' : e.2 = y.val := by rw [← T.symm_apply_apply e.2, hy]; rfl
      exact finiteCorner_no_cross_edge ha x y (Or.inl (by simpa [IsEdge, hx', hy'] using hE))
    have hNo' (x : finiteCornerUpper N a) (y : finiteCornerLower N a)
        (hx : T e.1 = Sum.inr (Sum.inr x)) (hy : T e.2 = Sum.inr (Sum.inl y)) : False := by
      have hx' : e.1 = x.val := by rw [← T.symm_apply_apply e.1, hx]; rfl
      have hy' : e.2 = y.val := by rw [← T.symm_apply_apply e.2, hy]; rfl
      exact finiteCorner_no_cross_edge ha y x (Or.inr (by simpa [IsEdge, hx', hy'] using hE))
    apply Finset.mem_union.mpr
    rcases hx : T e.1 with x | (x | x) <;> rcases hy : T e.2 with y | (y | y)
    · exact Or.inl (hL (x := Sum.inl x) (y := Sum.inl y) hx hy)
    · exact Or.inl (hL (x := Sum.inl x) (y := Sum.inr y) hx hy)
    · exact Or.inr (hR (x := Sum.inl x) (y := Sum.inr y) hx hy (Or.inr ⟨y,rfl⟩))
    · exact Or.inl (hL (x := Sum.inr x) (y := Sum.inl y) hx hy)
    · exact Or.inl (hL (x := Sum.inr x) (y := Sum.inr y) hx hy)
    · exact (hNo x y hx hy).elim
    · exact Or.inr (hR (x := Sum.inr x) (y := Sum.inl y) hx hy (Or.inl ⟨x,rfl⟩))
    · exact (hNo' x y hx hy).elim
    · exact Or.inr (hR (x := Sum.inr x) (y := Sum.inr y) hx hy (Or.inl ⟨x,rfl⟩))
  · intro he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp he with hl | hr
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hl
      exact (Finset.mem_filter.mp hp).2
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hr
      exact (Finset.mem_filter.mp hp).2.1

/-- The bottom row constrained by the row label. -/
private def bottom (hN : 0 < N) (i : Fin N) : V N := (i,⟨0,hN⟩)

/-- The left column constrained by the column label. -/
private def left (hN : 0 < N) (i : Fin N) : V N := (⟨0,hN⟩,i)

private def rowPin (ha : IsCornerCut a) (hN : 0 < N) (j : Fin N) :
    Fin N ⊕ finiteCornerLower N a :=
  Sum.elim Sum.inl (Sum.elim Sum.inr (fun _ => Sum.inl j)) (finiteCornerCutSplit (N := N) ha (bottom hN j))

private def colPin (ha : IsCornerCut a) (hN : 0 < N) (j : Fin N) :
    Fin N ⊕ finiteCornerUpper N a :=
  Sum.elim Sum.inl (Sum.elim (fun _ => Sum.inl j) Sum.inr) (finiteCornerCutSplit (N := N) ha (left hN j))

private theorem rowPin_correct (ha : IsCornerCut a) (hN : 0 < N) (j : Fin N) :
    leftEmbedding (N := N) ha (rowPin ha hN j) = bottom hN j := by
  let T := finiteCornerCutSplit (N := N) ha
  have H : finiteCornerOffset a (bottom hN j) ≤ 0 := finiteCorner_bottom_offset_nonpos j hN
  have hInv := T.symm_apply_apply (bottom hN j)
  rcases he : T (bottom hN j) with x | (x | x)
  · change T.symm (CornerSeparated.leftVertex (rowPin ha hN j)) = _
    rw [show rowPin ha hN j = Sum.inl x by simp [rowPin, ← show T = finiteCornerCutSplit (N := N) ha from rfl, he]]
    rw [← hInv, he]
    rfl
  · change T.symm (CornerSeparated.leftVertex (rowPin ha hN j)) = _
    rw [show rowPin ha hN j = Sum.inr x by simp [rowPin, ← show T = finiteCornerCutSplit (N := N) ha from rfl, he]]
    rw [← hInv, he]
    rfl
  · have he' : bottom hN j = x.val := by rw [← hInv, he]; rfl
    rw [he'] at H
    exact (not_lt.mpr H x.property).elim

private theorem colPin_correct (ha : IsCornerCut a) (hN : 0 < N) (j : Fin N) :
    rightEmbedding (N := N) ha (colPin ha hN j) = left hN j := by
  let T := finiteCornerCutSplit (N := N) ha
  have H : 0 ≤ finiteCornerOffset a (left hN j) := finiteCorner_left_offset_nonneg ha j hN
  have hInv := T.symm_apply_apply (left hN j)
  rcases he : T (left hN j) with x | (x | x)
  · change T.symm (CornerSeparated.rightVertex (colPin ha hN j)) = _
    rw [show colPin ha hN j = Sum.inl x by simp [colPin, ← show T = finiteCornerCutSplit (N := N) ha from rfl, he]]
    rw [← hInv, he]
    rfl
  · have he' : left hN j = x.val := by rw [← hInv, he]; rfl
    rw [he'] at H
    exact (not_lt.mpr H x.property).elim
  · change T.symm (CornerSeparated.rightVertex (colPin ha hN j)) = _
    rw [show colPin ha hN j = Sum.inr x by simp [colPin, ← show T = finiteCornerCutSplit (N := N) ha from rfl, he]]
    rw [← hInv, he]
    rfl

/-- The original corner minor before any cut is chosen. The row and column
maps give the boundary bits of each selected row and column of C_N. -/
noncomputable def cornerMinor (hN : 0 < N) (row col : ι → Fin N → Bool)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K) :
    Matrix ι ι (MvPolynomial (V N) K) := by
  classical
  exact Matrix.of fun i j => ∑ σ : V N → Bool,
    C (((if ∀ k, σ (bottom hN k) = row i k then 1 else 0) : K) *
      (if ∀ k, σ (left hN k) = col j k then 1 else 0) *
      ∏ e ∈ edges N, edge e.1 e.2 (σ e.1) (σ e.2)) *
    ∏ v : V N, CornerSeparated.siteActivity v (site v (σ v)) (σ v)

private noncomputable def separatedData (ha : IsCornerCut a) (hN : 0 < N) (row col : ι → Fin N → Bool)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K) :
    CornerSeparated.Data N (finiteCornerLower N a) (finiteCornerUpper N a) ι K := by
  classical
  let T := finiteCornerCutSplit (N := N) ha
  exact
    { site := fun v => site (T.symm v)
      edgeLeft := leftEdges (N := N) ha
      edgeRight := rightEdges (N := N) ha
      edge := fun u v => edge (T.symm u) (T.symm v)
      rowOK := fun i σ => decide (∀ k, σ (rowPin ha hN k) = row i k)
      colOK := fun j σ => decide (∀ k, σ (colPin ha hN k) = col j k) }

private theorem physical_edge_product_factor
    (ha : IsCornerCut a) (hN : 0 < N) (row col : ι → Fin N → Bool)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K)
    (σ : Split N a → Bool) :
    (∏ e ∈ edges N, edge e.1 e.2 (σ (finiteCornerCutSplit ha e.1)) (σ (finiteCornerCutSplit ha e.2))) =
      CornerSeparated.leftEdgeWeight (separatedData ha hN row col site edge)
        (σ ∘ CornerSeparated.leftVertex) *
      CornerSeparated.rightEdgeWeight (separatedData ha hN row col site edge)
        (σ ∘ CornerSeparated.rightVertex) := by
  classical
  rw [finiteCorner_edges_partition ha, Finset.prod_union (left_right_edges_disjoint (N := N) ha),
    Finset.prod_map, Finset.prod_map]
  simp [CornerSeparated.leftEdgeWeight, CornerSeparated.rightEdgeWeight, separatedData,
    leftEmbedding, rightEmbedding, Function.comp_def]

/-- The actual uncut spin sum, relabeled by the physical cut and strict
sides, is exactly the separated partition matrix. -/
theorem cornerMinor_rename_eq_partitionMatrix (ha : IsCornerCut a) (hN : 0 < N)
    (row col : ι → Fin N → Bool) (site : V N → Bool → K)
    (edge : V N → V N → Bool → Bool → K) :
    (cornerMinor hN row col site edge).map (rename (finiteCornerCutSplit ha)) =
      CornerSeparated.partitionMatrix (separatedData ha hN row col site edge) := by
  classical
  let T := finiteCornerCutSplit (N := N) ha
  let D := separatedData ha hN row col site edge
  apply Matrix.ext
  intro i j
  change ((rename T) ((cornerMinor hN row col site edge) i j)) = CornerSeparated.partitionMatrix D i j
  unfold cornerMinor CornerSeparated.partitionMatrix
  simp only [Matrix.of_apply, map_sum, map_mul, rename_C, map_prod]
  rw [← (T.arrowCongr (Equiv.refl Bool)).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  change _ * _ = _ * _
  have hrow :
      CornerSeparated.rowIndicator D i (σ ∘ CornerSeparated.leftVertex) =
        (if ∀ k, σ (T (bottom hN k)) = row i k then 1 else 0) := by
    simp only [CornerSeparated.rowIndicator, D, separatedData, Function.comp_apply, decide_eq_true_eq]
    congr 1
    apply propext
    apply forall_congr'
    intro k
    have h := congrArg T (rowPin_correct ha hN k)
    simpa [T, leftEmbedding] using
      congrArg (fun v => σ v = row i k) (by simpa [T, leftEmbedding] using h :
        CornerSeparated.leftVertex (rowPin ha hN k) = T (bottom hN k))
  have hcol :
      CornerSeparated.colIndicator D j (σ ∘ CornerSeparated.rightVertex) =
        (if ∀ k, σ (T (left hN k)) = col j k then 1 else 0) := by
    simp only [CornerSeparated.colIndicator, D, separatedData, Function.comp_apply, decide_eq_true_eq]
    congr 1
    apply propext
    apply forall_congr'
    intro k
    have h := congrArg T (colPin_correct ha hN k)
    simpa [T, rightEmbedding] using
      congrArg (fun v => σ v = col j k) (by simpa [T, rightEmbedding] using h :
        CornerSeparated.rightVertex (colPin ha hN k) = T (left hN k))
  have hs : (T.arrowCongr (Equiv.refl Bool)).symm σ = σ ∘ T := rfl
  rw [hs, hrow, hcol]
  congr 1
  · simp only [← map_prod, ← map_mul, Function.comp_apply, mul_assoc]
    rw [physical_edge_product_factor ha hN row col site edge σ]
  · apply Fintype.prod_equiv T
    intro v
    simp only [CornerSeparated.siteActivity, D, separatedData, map_mul, map_pow, rename_C, rename_X,
      Function.comp_apply, T, Equiv.symm_apply_apply]

/-- The actual finite corner minor satisfies the weighted cut-cost
inequality for every admissible cut. -/
theorem cornerMinor_cut_cost [Fintype ι] [DecidableEq ι]
    (ha : IsCornerCut a) (hN : 0 < N) (row col : ι → Fin N → Bool)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K)
    (m : V N →₀ ℕ) (hm : coeff m (cornerMinor hN row col site edge).det ≠ 0) :
    cornerFiniteMinimumWeight (Fintype.card ι) N ≤
      ∑ j : Fin N, (2*j.val+1) * m (finiteCornerCutPoint ha j) := by
  let T := finiteCornerCutSplit (N := N) ha
  have hm' : coeff (m.mapDomain T) (CornerSeparated.partitionMatrix
      (separatedData ha hN row col site edge)).det ≠ 0 := by
    rw [← cornerMinor_rename_eq_partitionMatrix ha hN row col site edge]
    change coeff (m.mapDomain T) ((rename T).mapMatrix (cornerMinor hN row col site edge)).det ≠ 0
    rw [← (rename T).map_det, coeff_rename_mapDomain T T.injective]
    exact hm
  have h := CornerSeparated.partitionMatrix_cut_cost _ _ hm'
  refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [show (Sum.inl j : Split N a) = T (finiteCornerCutPoint ha j) by
    exact (T.apply_symm_apply (Sum.inl j)).symm, Finsupp.mapDomain_apply T.injective]

end CornerPhysical
end IsingInAField
