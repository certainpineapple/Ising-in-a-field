import IsingInAField.CornerSpinBondLeadingCoeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ}

private abbrev CrossLayerIndex (N : ℕ) := Σ i : Fin N, Fin (i.val+1)

private def horizontalCross (N : ℕ) : CrossLayerIndex N ↪ V (N+1) × V (N+1) where
  toFun u := ((u.1.castSucc,⟨u.2.val,by omega⟩),(u.1.succ,⟨u.2.val,by omega⟩))
  inj' x y h := by
    apply Sigma.ext
    · exact Fin.ext (congrArg (fun e : V (N+1) × V (N+1) => e.1.1.val) h)
    · apply (Fin.heq_ext_iff (congrArg (fun e : V (N+1) × V (N+1) => e.1.1.val+1) h)).mpr
      exact congrArg (fun e : V (N+1) × V (N+1) => e.1.2.val) h

private def transposeCornerEdge (N : ℕ) : (V N × V N) ≃ (V N × V N) :=
  Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.prodComm _ _)

private def verticalCross (N : ℕ) : CrossLayerIndex N ↪ V (N+1) × V (N+1) :=
  (horizontalCross N).trans (transposeCornerEdge (N+1)).toEmbedding

private def layerOf (v : V (N+1)) : Fin (N+1) :=
  ⟨cornerGridLayer (finiteCornerVal v),max_lt v.1.isLt v.2.isLt⟩

private theorem horizontalCross_layers (u : CrossLayerIndex N) :
    layerOf ((horizontalCross N) u).1 = u.1.castSucc ∧
    layerOf ((horizontalCross N) u).2 = u.1.succ := by
  constructor <;> apply Fin.ext
  · change max u.1.val u.2.val = u.1.val
    exact max_eq_left (Nat.le_of_lt_succ u.2.isLt)
  · change max (u.1.val+1) u.2.val = u.1.val+1
    exact max_eq_left u.2.isLt.le

private theorem verticalCross_layers (u : CrossLayerIndex N) :
    layerOf ((verticalCross N) u).1 = u.1.castSucc ∧
    layerOf ((verticalCross N) u).2 = u.1.succ := by
  obtain ⟨h₁,h₂⟩ := horizontalCross_layers u
  constructor <;> apply Fin.ext
  · exact (max_comm _ _).trans (congrArg Fin.val h₁)
  · exact (max_comm _ _).trans (congrArg Fin.val h₂)

private theorem cornerGridStep_coords {p q : CornerGridVertex} (h : CornerGridStep p q) :
    (q.1 = p.1+1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2+1) := by
  cases h <;> simp

private theorem crossLayer_edges (N : ℕ) :
    ((CornerPhysical.edges (N+1)).filter (fun e => layerOf e.1 ≠ layerOf e.2)) =
      (Finset.univ.map (horizontalCross N)) ∪ (Finset.univ.map (verticalCross N)) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨hE,hneq⟩ := Finset.mem_filter.mp he
    have hedge := (Finset.mem_filter.mp hE).2
    change CornerGridStep (finiteCornerVal e.1) (finiteCornerVal e.2) at hedge
    rcases cornerGridStep_coords hedge with ⟨h₂x,h₂y⟩ | ⟨h₂x,h₂y⟩
    · have hle : e.1.2.val ≤ e.1.1.val := by
        by_contra! hgt
        apply hneq
        apply Fin.ext
        change max e.1.1.val e.1.2.val = max e.2.1.val e.2.2.val
        change e.2.1.val = e.1.1.val+1 at h₂x
        change e.2.2.val = e.1.2.val at h₂y
        rw [h₂x,h₂y,max_eq_right hgt.le,max_eq_right (by omega)]
      let i : Fin N := ⟨e.1.1.val,by
        change e.2.1.val = e.1.1.val+1 at h₂x
        have := e.2.1.isLt
        omega⟩
      let j : Fin (i.val+1) := ⟨e.1.2.val,by exact Nat.lt_succ_of_le hle⟩
      refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨i,j⟩,Finset.mem_univ _,?_⟩)
      exact Prod.ext rfl (Prod.ext (Fin.ext h₂x.symm) (Fin.ext h₂y.symm))
    · have hle : e.1.1.val ≤ e.1.2.val := by
        by_contra! hgt
        apply hneq
        apply Fin.ext
        change max e.1.1.val e.1.2.val = max e.2.1.val e.2.2.val
        change e.2.1.val = e.1.1.val at h₂x
        change e.2.2.val = e.1.2.val+1 at h₂y
        rw [h₂x,h₂y,max_eq_left hgt.le,max_eq_left (by omega)]
      let i : Fin N := ⟨e.1.2.val,by
        change e.2.2.val = e.1.2.val+1 at h₂y
        have := e.2.2.isLt
        omega⟩
      let j : Fin (i.val+1) := ⟨e.1.1.val,by exact Nat.lt_succ_of_le hle⟩
      refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨i,j⟩,Finset.mem_univ _,?_⟩)
      exact Prod.ext rfl (Prod.ext (Fin.ext h₂x.symm) (Fin.ext h₂y.symm))
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨h1,h2⟩ := horizontalCross_layers u
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · exact CornerGridStep.right _ _
      · rw [h1,h2]
        intro h
        have he := congrArg Fin.val h
        simp at he
    · obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨h1,h2⟩ := verticalCross_layers u
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · exact CornerGridStep.up _ _
      · rw [h1,h2]
        intro h
        have he := congrArg Fin.val h
        simp at he

private theorem disjoint_crossLayer (N : ℕ) :
    Disjoint (Finset.univ.map (horizontalCross N)) (Finset.univ.map (verticalCross N)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp h₁
  obtain ⟨v,_,h⟩ := Finset.mem_map.mp h₂
  have h₁ := congrArg (fun e : V (N+1) × V (N+1) => e.1.1.val) h
  have h₂ := congrArg (fun e : V (N+1) × V (N+1) => e.2.1.val) h
  change v.2.val = u.1.val at h₁
  change v.2.val = u.1.val + 1 at h₂
  omega

/-- In the actual positive-direction bond set, a spin constant along
layers contributes exactly 2(i+1) copies of its bond weight between layers
i and i+1. The remaining bonds have equal spins and unit weight. -/
theorem prod_cornerLayer_internalBonds {K : Type*} [CommMonoid K] (q : K) (s : Bits (N+1)) :
    (∏ e ∈ CornerPhysical.edges (N+1), cornerSpinBond q (s (layerOf e.1)) (s (layerOf e.2))) =
      ∏ i : Fin N, (cornerSpinBond q (s i.castSucc) (s i.succ))^(2*(i.val+1)) := by
  classical
  let f (e : V (N+1) × V (N+1)) := cornerSpinBond q (s (layerOf e.1)) (s (layerOf e.2))
  change (∏ e ∈ CornerPhysical.edges (N+1), f e) = _
  rw [← Finset.prod_filter_mul_prod_filter_not (CornerPhysical.edges (N+1))
    (fun e => layerOf e.1 ≠ layerOf e.2) f]
  have h1 : (∏ e ∈ (CornerPhysical.edges (N+1)).filter (fun e => ¬layerOf e.1 ≠ layerOf e.2),
      f e) = 1 := by
    apply Finset.prod_eq_one
    intro e he
    have hh := not_not.mp (Finset.mem_filter.mp he).2
    simp [f,hh,cornerSpinBond]
  rw [h1,mul_one,crossLayer_edges, Finset.prod_union (disjoint_crossLayer N),Finset.prod_map,Finset.prod_map]
  have hh (u : CrossLayerIndex N) : f (horizontalCross N u) =
      cornerSpinBond q (s u.1.castSucc) (s u.1.succ) := by
    dsimp only [f]
    rw [(horizontalCross_layers u).1,(horizontalCross_layers u).2]
  have hv (u : CrossLayerIndex N) : f (verticalCross N u) =
      cornerSpinBond q (s u.1.castSucc) (s u.1.succ) := by
    dsimp only [f]
    rw [(verticalCross_layers u).1,(verticalCross_layers u).2]
  simp_rw [hh, hv, Fintype.prod_sigma]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin, ← pow_add]
  rw [two_mul]

/-- The right and top of the corner each meet a fixed-plus exterior.
The axes meeting the other corners remain open. -/
def cornerPlusExteriorSite {K : Type*} [CommMonoid K]
    (q : K) (v : V N) (b : Bool) : K :=
  (if v.1.val+1 = N then cornerSpinBond q b false else 1) *
    (if v.2.val+1 = N then cornerSpinBond q b false else 1)

private theorem layerOf_incident_exterior_left (i j : Fin (N+1))
    (h : i.val+1 = N+1) : layerOf (i,j) = Fin.last N := by
  apply Fin.ext
  change max i.val j.val = N
  have hi : i.val = N := by omega
  rw [hi,max_eq_left (Nat.le_of_lt_succ j.isLt)]

private theorem layerOf_incident_exterior_right (i j : Fin (N+1))
    (h : j.val+1 = N+1) : layerOf (i,j) = Fin.last N := by
  apply Fin.ext
  change max i.val j.val = N
  have hj : j.val = N := by omega
  rw [hj,max_eq_right (Nat.le_of_lt_succ i.isLt)]

/-- A layer-constant configuration has 2(N+1) genuine fixed-plus exterior
bonds on its last layer, including the two bonds at the far corner. -/
theorem cornerLayerSpinWeight_plusExterior {K : Type*} [Field K] (q : K) (s : Bits (N+1)) :
    cornerLayerSpinWeight (cornerPlusExteriorSite q) q s =
      (cornerSpinBond q (s (Fin.last N)) false)^(2*(N+1)) *
      ∏ i : Fin N, (cornerSpinBond q (s i.castSucc) (s i.succ))^(2*(i.val+1)) := by
  classical
  let b := cornerSpinBond q (s (Fin.last N)) false
  have hsite : (∏ v : V (N+1), cornerPlusExteriorSite q v (s (layerOf v))) = b^(2*(N+1)) := by
    have hleft (v : V (N+1)) :
        (if v.1.val+1 = N+1 then cornerSpinBond q (s (layerOf v)) false else 1) =
        if v.1 = Fin.last N then b else 1 := by
      by_cases h : v.1.val+1 = N+1
      · have he : v.1 = Fin.last N := Fin.ext (by simpa using Nat.add_right_cancel h)
        rw [if_pos h, if_pos he, layerOf_incident_exterior_left _ _ h]
      · have he : v.1 ≠ Fin.last N := fun he => h (by rw [he]; rfl)
        rw [if_neg h, if_neg he]
    have hright (v : V (N+1)) :
        (if v.2.val+1 = N+1 then cornerSpinBond q (s (layerOf v)) false else 1) =
        if v.2 = Fin.last N then b else 1 := by
      by_cases h : v.2.val+1 = N+1
      · have he : v.2 = Fin.last N := Fin.ext (by simpa using Nat.add_right_cancel h)
        rw [if_pos h,if_pos he,layerOf_incident_exterior_right _ _ h]
      · have he : v.2 ≠ Fin.last N := fun he => h (by rw [he]; rfl)
        rw [if_neg h,if_neg he]
    simp only [cornerPlusExteriorSite,hleft,hright,Finset.prod_mul_distrib]
    rw [Fintype.prod_prod_type,Fintype.prod_prod_type_right (fun v : V (N+1) =>
      if v.2 = Fin.last N then b else 1)]
    have hi (x : Fin (N+1)) :
        (∏ _ : Fin (N+1), if x = Fin.last N then b else 1) =
          (if x = Fin.last N then b else 1)^(N+1) := by simp
    simp_rw [hi]
    have hf : (∏ i : Fin (N+1), (if i = Fin.last N then b else 1)^(N+1)) = b^(N+1) := by
      rw [Finset.prod_eq_single (Fin.last N)]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [hf,← pow_add,two_mul]
  change (∏ v : V (N+1), cornerPlusExteriorSite q v (s (layerOf v))) *
    (∏ e ∈ CornerPhysical.edges (N+1), cornerSpinBond q (s (layerOf e.1)) (s (layerOf e.2))) = _
  rw [hsite,prod_cornerLayer_internalBonds]

end CornerActualScan
end IsingInAField
