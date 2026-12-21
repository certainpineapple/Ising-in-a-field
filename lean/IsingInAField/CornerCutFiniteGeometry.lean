import IsingInAField.CornerCutGeometry
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

namespace IsingInAField

abbrev FiniteCornerVertex (N : ℕ) := Fin N × Fin N

def finiteCornerVal {N : ℕ} (p : FiniteCornerVertex N) : CornerGridVertex := (p.1.val,p.2.val)

def finiteCornerOffset {N : ℕ} (a : ℕ → ℕ) (p : FiniteCornerVertex N) : ℤ :=
  cornerCutOffset a (finiteCornerVal p)

def finiteCornerLower (N : ℕ) (a : ℕ → ℕ) := {p : FiniteCornerVertex N // finiteCornerOffset a p < 0}
def finiteCornerUpper (N : ℕ) (a : ℕ → ℕ) := {p : FiniteCornerVertex N // 0 < finiteCornerOffset a p}

instance (N : ℕ) (a : ℕ → ℕ) : Fintype (finiteCornerLower N a) :=
  inferInstanceAs (Fintype {p : FiniteCornerVertex N // finiteCornerOffset a p < 0})
instance (N : ℕ) (a : ℕ → ℕ) : Fintype (finiteCornerUpper N a) :=
  inferInstanceAs (Fintype {p : FiniteCornerVertex N // 0 < finiteCornerOffset a p})
instance (N : ℕ) (a : ℕ → ℕ) : DecidableEq (finiteCornerLower N a) := inferInstanceAs (DecidableEq (Subtype _))
instance (N : ℕ) (a : ℕ → ℕ) : DecidableEq (finiteCornerUpper N a) := inferInstanceAs (DecidableEq (Subtype _))

private def finiteCornerLayer {N : ℕ} (p : FiniteCornerVertex N) : Fin N :=
  ⟨cornerGridLayer (finiteCornerVal p), max_lt p.1.isLt p.2.isLt⟩

/-- The selected vertex on each of the N actual finite corner layers. -/
def finiteCornerCutPoint {N : ℕ} {a : ℕ → ℕ} (ha : IsCornerCut a) (i : Fin N) :
    FiniteCornerVertex N :=
  let p := cornerLayerVertex i.val (a i.val)
  have hp : max p.1 p.2 = i.val := (cornerLayerVertex_coordinates i.val _ (ha.1 _)).1
  (⟨p.1, lt_of_le_of_lt (le_max_left _ _) (hp.symm ▸ i.isLt)⟩,
   ⟨p.2, lt_of_le_of_lt (le_max_right _ _) (hp.symm ▸ i.isLt)⟩)

@[simp] theorem finiteCornerVal_cutPoint {N : ℕ} {a : ℕ → ℕ} (ha : IsCornerCut a) (i : Fin N) :
    finiteCornerVal (finiteCornerCutPoint ha i) = cornerLayerVertex i.val (a i.val) := rfl

@[simp] theorem finiteCornerOffset_cutPoint {N : ℕ} {a : ℕ → ℕ} (ha : IsCornerCut a) (i : Fin N) :
    finiteCornerOffset a (finiteCornerCutPoint ha i) = 0 := by
  obtain ⟨hl,hj⟩ := cornerLayerVertex_coordinates i.val (a i.val) (ha.1 i.val)
  simp [finiteCornerOffset, cornerCutOffset, hl, hj]

private theorem finiteCornerLayer_cutPoint {N : ℕ} {a : ℕ → ℕ} (ha : IsCornerCut a) (i : Fin N) :
    finiteCornerLayer (finiteCornerCutPoint ha i) = i := by
  apply Fin.ext
  exact (cornerLayerVertex_coordinates i.val (a i.val) (ha.1 i.val)).1

private theorem cutPoint_finiteCornerLayer_of_offset_zero {N : ℕ} {a : ℕ → ℕ}
    (ha : IsCornerCut a) (p : FiniteCornerVertex N) (hz : finiteCornerOffset a p = 0) :
    finiteCornerCutPoint ha (finiteCornerLayer p) = p := by
  have hi : a (cornerGridLayer (finiteCornerVal p)) = cornerGridIndex (finiteCornerVal p) := by
    unfold finiteCornerOffset cornerCutOffset at hz
    omega
  have he : finiteCornerVal (finiteCornerCutPoint ha (finiteCornerLayer p)) = finiteCornerVal p := by
    rw [finiteCornerVal_cutPoint]
    change cornerLayerVertex (cornerGridLayer (finiteCornerVal p)) (a (cornerGridLayer (finiteCornerVal p))) = _
    rw [hi, cornerLayerVertex_layer_index]
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

/-- The physical vertex set partitions into cut sites and the two open
sides defined by the signed offset. -/
def finiteCornerCutSplit {N : ℕ} {a : ℕ → ℕ} (ha : IsCornerCut a) :
    FiniteCornerVertex N ≃ Fin N ⊕ (finiteCornerLower N a ⊕ finiteCornerUpper N a) where
  toFun p :=
    if hz : finiteCornerOffset a p = 0 then Sum.inl (finiteCornerLayer p)
    else if hn : finiteCornerOffset a p < 0 then Sum.inr (Sum.inl ⟨p,hn⟩)
    else Sum.inr (Sum.inr ⟨p,by omega⟩)
  invFun := Sum.elim (finiteCornerCutPoint ha) (Sum.elim Subtype.val Subtype.val)
  left_inv p := by
    dsimp
    split
    · exact cutPoint_finiteCornerLayer_of_offset_zero ha p (by assumption)
    · split <;> rfl
  right_inv s := by
    rcases s with i | (⟨p,hp⟩ | ⟨p,hp⟩)
    · simp [finiteCornerLayer_cutPoint]
    · simp [show finiteCornerOffset a p ≠ 0 by omega, hp]
    · simp [show finiteCornerOffset a p ≠ 0 by omega, show ¬finiteCornerOffset a p < 0 by omega]

/-- No physical nearest-neighbor edge joins the two strict sides. -/
theorem finiteCorner_no_cross_edge {N : ℕ} {a : ℕ → ℕ} (ha : IsCornerCut a)
    (p : finiteCornerLower N a) (q : finiteCornerUpper N a) :
    ¬ CornerGridAdj (finiteCornerVal p.val) (finiteCornerVal q.val) := by
  intro h
  have hp : cornerCutOffset a (finiteCornerVal p.val) < 0 := p.property
  have hq : 0 < cornerCutOffset a (finiteCornerVal q.val) := q.property
  exact (not_lt.mpr hq.le) ((cornerGridAdj_offset_sign ha h hp.ne hq.ne').mp hp)

/-- Bottom pins lie on the lower side or on the cut. -/
theorem finiteCorner_bottom_offset_nonpos {N : ℕ} {a : ℕ → ℕ} (x : Fin N) (hN : 0 < N) :
    finiteCornerOffset a (x,⟨0,hN⟩) ≤ 0 := by
  simp [finiteCornerOffset, finiteCornerVal, cornerCutOffset, cornerGridIndex, cornerGridLayer]

/-- Left pins lie on the upper side or on the cut. -/
theorem finiteCorner_left_offset_nonneg {N : ℕ} {a : ℕ → ℕ} (ha : IsCornerCut a)
    (y : Fin N) (hN : 0 < N) :
    0 ≤ finiteCornerOffset a (⟨0,hN⟩,y) := by
  have hy := ha.1 y.val
  unfold cornerLayerWidth at hy
  simp only [finiteCornerOffset, finiteCornerVal, cornerCutOffset, cornerGridIndex, cornerGridLayer,
    max_eq_right (Nat.zero_le y.val)]
  split <;> omega

end IsingInAField
