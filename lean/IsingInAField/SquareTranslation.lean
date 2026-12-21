import IsingInAField.SquareLogClusters
import IsingInAField.FormalLogTaylor

open scoped BigOperators

namespace IsingInAField

/-- Translation by a fixed vector is a bijection of the square lattice. -/
def squareTranslate (t : LatticeVertex) : LatticeVertex ≃ LatticeVertex where
  toFun v := (v.1 + t.1, v.2 + t.2)
  invFun v := (v.1 - t.1, v.2 - t.2)
  left_inv _ := Prod.ext (Int.add_sub_cancel _ _) (Int.add_sub_cancel _ _)
  right_inv _ := Prod.ext (Int.sub_add_cancel _ _) (Int.sub_add_cancel _ _)

/-- The induced bijection of oriented pairs of square-lattice vertices. -/
def squareTranslateEdge (t : LatticeVertex) :
    (LatticeVertex × LatticeVertex) ≃ (LatticeVertex × LatticeVertex) :=
  Equiv.prodCongr (squareTranslate t) (squareTranslate t)

private theorem left_translate (t : LatticeVertex) :
    left ∘ squareTranslate t = squareTranslate t ∘ left := by
  funext v
  exact Prod.ext (by change v.1 + t.1 - 1 = v.1 - 1 + t.1; omega) rfl

private theorem down_translate (t : LatticeVertex) :
    down ∘ squareTranslate t = squareTranslate t ∘ down := by
  funext v
  exact Prod.ext rfl (by change v.2 + t.2 - 1 = v.2 - 1 + t.2; omega)

private theorem rightEdge_translate (t : LatticeVertex) :
    rightEdge ∘ squareTranslate t = squareTranslateEdge t ∘ rightEdge := by
  funext v
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change v.1 + t.1 + 1 = v.1 + 1 + t.1
  omega

private theorem upEdge_translate (t : LatticeVertex) :
    upEdge ∘ squareTranslate t = squareTranslateEdge t ∘ upEdge := by
  funext v
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change v.2 + t.2 + 1 = v.2 + 1 + t.2
  omega

/-- Translating a region translates all of its incident bonds. -/
theorem squareEdges_translate (U : Finset LatticeVertex) (t : LatticeVertex) :
    squareEdges (U.image (squareTranslate t)) =
      (squareEdges U).image (squareTranslateEdge t) := by
  simp only [squareEdges, Finset.image_union, Finset.image_image, left_translate,
    down_translate, rightEdge_translate, upEdge_translate, ← Function.comp_assoc]

private theorem mem_image_equiv_iff {α β : Type*} [DecidableEq β]
    (e : α ≃ β) (S : Finset α) (x : α) : e x ∈ S.image e ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
    exact e.injective hyx ▸ hy
  · exact Finset.mem_image_of_mem e

/-- Translating the region and the selected vertices translates the induced
internal bonds. -/
theorem squareInternalEdges_translate (U S : Finset LatticeVertex) (t : LatticeVertex) :
    internalEdges (squareEdges (U.image (squareTranslate t))) (S.image (squareTranslate t)) =
      (internalEdges (squareEdges U) S).image (squareTranslateEdge t) := by
  rw [squareEdges_translate]
  ext e
  obtain ⟨d, rfl⟩ := (squareTranslateEdge t).surjective e
  simp only [internalEdges, Finset.mem_filter, mem_image_equiv_iff]
  change (_ ∧ (squareTranslate t d.1 ∈ S.image (squareTranslate t) ∧
    squareTranslate t d.2 ∈ S.image (squareTranslate t))) ↔ _
  simp only [mem_image_equiv_iff]

/-- The internal bond count is invariant under simultaneous translation. -/
theorem squareInternalEdges_card_translate (U S : Finset LatticeVertex) (t : LatticeVertex) :
    (internalEdges (squareEdges (U.image (squareTranslate t)))
      (S.image (squareTranslate t))).card = (internalEdges (squareEdges U) S).card := by
  rw [squareInternalEdges_translate, Finset.card_image_of_injective _ (squareTranslateEdge t).injective]

/-- The weight of a minus-set contribution to the square activity series is
invariant under simultaneous translation of the region and the minus set. -/
theorem squareActivityWeight_translate {R : Type*} [Monoid R]
    (U S : Finset LatticeVertex) (t : LatticeVertex) (q : R) :
    (q ^ 2) ^ (2 * (S.image (squareTranslate t)).card -
      (internalEdges (squareEdges (U.image (squareTranslate t)))
        (S.image (squareTranslate t))).card) =
      (q ^ 2) ^ (2 * S.card - (internalEdges (squareEdges U) S).card) := by
  rw [squareInternalEdges_card_translate, Finset.card_image_of_injective _ (squareTranslate t).injective]

private theorem antidiagonal_relabel {V : Type*} [DecidableEq V] (e : V ≃ V)
    (d : V →₀ ℕ) :
    Finset.antidiagonal (Finsupp.domCongr e d) =
      (Finset.antidiagonal d).map
        ((Finsupp.domCongr e).toEquiv.prodCongr (Finsupp.domCongr e).toEquiv).toEmbedding := by
  let m := (Finsupp.domCongr (M := ℕ) e)
  let p := m.toEquiv.prodCongr m.toEquiv
  ext a
  obtain ⟨b, rfl⟩ := p.surjective a
  change p b ∈ Finset.antidiagonal (m d) ↔ p b ∈ (Finset.antidiagonal d).map p.toEmbedding
  rw [Finset.mem_map_equiv, Finset.mem_antidiagonal, Finset.mem_antidiagonal, Equiv.symm_apply_apply]
  change m b.1 + m b.2 = m d ↔ b.1 + b.2 = d
  rw [← map_add, m.injective.eq_iff]

private noncomputable def relabelSeries {V K : Type*} [Field K] (e : V ≃ V) :
    MvPowerSeries V K →+* MvPowerSeries V K where
  toFun f d := f ((Finsupp.domCongr e).symm d)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by
    classical
    apply MvPowerSeries.ext
    intro d
    change MvPowerSeries.coeff K ((Finsupp.domCongr e).symm d) 1 =
      MvPowerSeries.coeff K d 1
    have hz : (Finsupp.domCongr e).symm d = 0 ↔ d = 0 := by
      rw [← map_zero (Finsupp.domCongr (M := ℕ) e).symm]
      exact (Finsupp.domCongr (M := ℕ) e).symm.injective.eq_iff
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one, if_congr hz rfl rfl]
  map_mul' f g := by
    classical
    apply MvPowerSeries.ext
    intro d
    obtain ⟨a, rfl⟩ := (Finsupp.domCongr e).surjective d
    let f' : MvPowerSeries V K := fun d => f ((Finsupp.domCongr e).symm d)
    let g' : MvPowerSeries V K := fun d => g ((Finsupp.domCongr e).symm d)
    change MvPowerSeries.coeff K ((Finsupp.domCongr e).symm (Finsupp.domCongr e a)) (f * g) =
      MvPowerSeries.coeff K (Finsupp.domCongr e a) (f' * g')
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, antidiagonal_relabel, Finset.sum_map]
    change (∑ b ∈ Finset.antidiagonal ((Finsupp.domCongr e).symm (Finsupp.domCongr e a)), MvPowerSeries.coeff K b.1 f * MvPowerSeries.coeff K b.2 g) =
      ∑ b ∈ Finset.antidiagonal a,
        f ((Finsupp.domCongr e).symm (Finsupp.domCongr e b.1)) *
          g ((Finsupp.domCongr e).symm (Finsupp.domCongr e b.2))
    simp only [AddEquiv.symm_apply_apply, MvPowerSeries.coeff_apply]

private theorem coeff_relabelSeries {V K : Type*} [Field K]
    (e : V ≃ V) (f : MvPowerSeries V K) (d : V →₀ ℕ) :
    MvPowerSeries.coeff K (Finsupp.domCongr e d) (relabelSeries e f) =
      MvPowerSeries.coeff K d f := by
  change f ((Finsupp.domCongr e).symm (Finsupp.domCongr e d)) = f d
  rw [AddEquiv.symm_apply_apply]

private theorem relabelSeries_monomial {V K : Type*} [Field K] (e : V ≃ V)
    (d : V →₀ ℕ) (a : K) :
    relabelSeries e (MvPowerSeries.monomial K d a) =
      MvPowerSeries.monomial K (Finsupp.domCongr e d) a := by
  classical
  apply MvPowerSeries.ext
  intro n
  obtain ⟨m, rfl⟩ := (Finsupp.domCongr e).surjective n
  rw [coeff_relabelSeries, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  simp only [(Finsupp.domCongr e).injective.eq_iff]

private theorem relabelSeries_C {V K : Type*} [Field K] (e : V ≃ V) (a : K) :
    relabelSeries e (MvPowerSeries.C V K a) = MvPowerSeries.C V K a := by
  rw [← MvPowerSeries.monomial_zero_eq_C_apply, relabelSeries_monomial, map_zero]

private theorem relabelSeries_X {V K : Type*} [Field K] (e : V ≃ V) (v : V) :
    relabelSeries e (MvPowerSeries.X v : MvPowerSeries V K) = MvPowerSeries.X (e v) := by
  rw [MvPowerSeries.X, relabelSeries_monomial, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single, MvPowerSeries.X]

private theorem powerset_map_equiv {V : Type*} (e : V ≃ V) (U : Finset V) :
    (U.map e.toEmbedding).powerset = U.powerset.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
  classical
  ext S
  let T := S.map e.symm.toEmbedding
  have hT : T.map e.toEmbedding = S := by
    ext v
    simp [T, Finset.mem_map_equiv]
  rw [← hT, Finset.mem_powerset, Finset.map_subset_map]
  change T ⊆ U ↔ (Finset.mapEmbedding e.toEmbedding) T ∈
    U.powerset.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  simp only [Finset.mem_map, Finset.mem_powerset, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply]
  constructor
  · exact fun h => ⟨T, h, rfl⟩
  · rintro ⟨A, hA, hAT⟩
    exact Finset.map_injective _ hAT ▸ hA

private theorem relabelSeries_squareActivitySeries {K : Type*} [Field K] [CharZero K]
    (t : LatticeVertex) (U : Finset LatticeVertex) (q : K) :
    relabelSeries (squareTranslate t) (squareActivitySeries U q) =
      squareActivitySeries (U.image (squareTranslate t)) q := by
  classical
  have hmap : U.map (squareTranslate t).toEmbedding = U.image (squareTranslate t) :=
    Finset.map_eq_image _ _
  rw [squareActivitySeries_eq_internal_bond_sum, squareActivitySeries_eq_internal_bond_sum,
    map_sum, ← hmap,
    powerset_map_equiv, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [map_mul, map_prod, relabelSeries_C, relabelSeries_X, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
    Finset.prod_map]
  rw [hmap]
  have hS : S.map (squareTranslate t).toEmbedding = S.image (squareTranslate t) :=
    Finset.map_eq_image _ _
  rw [hS, squareActivityWeight_translate]
  rfl

private theorem relabelSeries_formalLogTaylor {V K : Type*} [Field K] [CharZero K]
    (e : V ≃ V) (f : MvPowerSeries V K) (n : ℕ) :
    relabelSeries e (formalLogTaylor f n) = formalLogTaylor (relabelSeries e f) n := by
  simp only [formalLogTaylor, MvPowerSeries.smul_eq_C_mul, map_neg, map_sum,
    map_mul, relabelSeries_C, map_pow, map_sub, map_one]

/-- Relabeling the full multiplicity vector by a lattice translation preserves
its formal-log coefficient in the translated region. -/
theorem coeff_squareActivityLog_translate {K : Type*} [Field K] [CharZero K]
    (t : LatticeVertex) (U : Finset LatticeVertex) (q : K) (d : LatticeVertex →₀ ℕ) :
    MvPowerSeries.coeff K (Finsupp.domCongr (squareTranslate t) d)
      (squareActivityLogSeries (U.image (squareTranslate t)) q) =
      MvPowerSeries.coeff K d (squareActivityLogSeries U q) := by
  let d' := Finsupp.domCongr (squareTranslate t) d
  let n := max d.degree d'.degree
  unfold squareActivityLogSeries
  rw [coeff_formalLog_eq_taylor _ (by simp) d' n (le_max_right _ _),
    coeff_formalLog_eq_taylor _ (by simp) d n (le_max_left _ _),
    ← relabelSeries_squareActivitySeries,
    ← relabelSeries_formalLogTaylor, coeff_relabelSeries]
end IsingInAField
