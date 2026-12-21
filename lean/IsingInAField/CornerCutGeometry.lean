import IsingInAField.CornerCutGrid
import Mathlib.Logic.Relation

namespace IsingInAField

abbrev CornerGridVertex := ℕ × ℕ

/-- Zero-indexed version of the manuscript layer and its boundary enumeration. -/
def cornerGridLayer (p : CornerGridVertex) : ℕ := max p.1 p.2

def cornerGridIndex (p : CornerGridVertex) : ℕ :=
  if p.2 ≤ p.1 then p.2 else 2*p.2-p.1

def cornerLayerVertex (i a : ℕ) : CornerGridVertex :=
  if a ≤ i then (i,a) else (2*i-a,i)

theorem cornerGridIndex_lt_width (p : CornerGridVertex) :
    cornerGridIndex p < cornerLayerWidth (cornerGridLayer p) := by
  rcases p with ⟨x,y⟩
  unfold cornerGridIndex cornerGridLayer cornerLayerWidth
  by_cases h : y ≤ x
  · simp only [h, if_true, max_eq_left h]
    omega
  · simp only [h, if_false, max_eq_right (by omega : x ≤ y)]
    omega

theorem cornerLayerVertex_coordinates (i a : ℕ) (ha : a < cornerLayerWidth i) :
    cornerGridLayer (cornerLayerVertex i a) = i ∧ cornerGridIndex (cornerLayerVertex i a) = a := by
  unfold cornerLayerVertex cornerGridLayer cornerGridIndex
  unfold cornerLayerWidth at ha
  by_cases h : a ≤ i
  · simp [h, max_eq_left h]
  · have h' : 2*i-a < i := by omega
    simp [h, not_le.mpr h', max_eq_right h'.le]
    omega

theorem cornerLayerVertex_layer_index (p : CornerGridVertex) :
    cornerLayerVertex (cornerGridLayer p) (cornerGridIndex p) = p := by
  rcases p with ⟨x,y⟩
  unfold cornerLayerVertex cornerGridLayer cornerGridIndex
  by_cases h : y ≤ x
  · simp [h, max_eq_left h]
  · have ht : ¬2*y-x ≤ y := by omega
    simp [h, ht, max_eq_right (by omega : x ≤ y)]
    omega

/-- The nearest-neighbor edges of the natural-coordinate corner. -/
inductive CornerGridStep : CornerGridVertex → CornerGridVertex → Prop
  | right (x y : ℕ) : CornerGridStep (x,y) (x+1,y)
  | up (x y : ℕ) : CornerGridStep (x,y) (x,y+1)

def CornerGridAdj (p q : CornerGridVertex) : Prop :=
  CornerGridStep p q ∨ CornerGridStep q p

/-- Same-layer edges move one index, while an outward edge keeps the index
on the lower half and adds two on the upper half. -/
theorem cornerGridStep_classify {p q : CornerGridVertex} (h : CornerGridStep p q) :
    (cornerGridLayer q = cornerGridLayer p ∧
      (cornerGridIndex q = cornerGridIndex p + 1 ∨ cornerGridIndex p = cornerGridIndex q + 1)) ∨
    (cornerGridLayer q = cornerGridLayer p + 1 ∧
      ((cornerGridIndex p ≤ cornerGridLayer p ∧ cornerGridIndex q = cornerGridIndex p) ∨
       (cornerGridLayer p ≤ cornerGridIndex p ∧ cornerGridIndex q = cornerGridIndex p + 2))) := by
  cases h with
  | right x y =>
    rcases le_or_gt y x with h | h
    · simp [cornerGridLayer, cornerGridIndex, h, max_eq_left h, Nat.le_succ_of_le h,
        max_eq_left (Nat.le_succ_of_le h)]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with he | hl
      · have hd : 2*y-x = y+1 := by omega
        simp [cornerGridLayer, cornerGridIndex, not_le.mpr h, max_eq_right h.le, hd,
          max_eq_right (Nat.succ_le_of_lt h), he, (show y ≤ x+1 by omega)]
        omega
      · have hd : 2*y-(x+1)+1 = 2*y-x := by omega
        simp [cornerGridLayer, cornerGridIndex, not_le.mpr h, not_le.mpr hl,
          max_eq_right h.le, max_eq_right hl.le, hd]
  | up x y =>
    rcases le_or_gt x y with h | h
    · have hd : 2*(y+1)-x = 2*y-x+2 := by omega
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp [cornerGridLayer, cornerGridIndex, hd, not_le.mpr (Nat.lt_succ_self x),
          max_eq_right (Nat.le_succ x), show 2*x-x=x by omega]
      · have hlt' : x < y+1 := by omega
        simp [cornerGridLayer, cornerGridIndex, hd, not_le.mpr hlt, not_le.mpr hlt',
          max_eq_right h, max_eq_right hlt'.le, show y ≤ 2*y-x by omega]
    · simp [cornerGridLayer, cornerGridIndex, h.le, Nat.succ_le_of_lt h,
        max_eq_left h.le, max_eq_left (Nat.succ_le_of_lt h)]

/-- Each layer receives an index in range. The next index can increase by
at most two, with the two extra restrictions at the ends of each layer. -/
def IsCornerCut (a : ℕ → ℕ) : Prop :=
  (∀ i, a i < cornerLayerWidth i) ∧
  (∀ i, a i ≤ a (i+1) ∧ a (i+1) ≤ a i+2 ∧
    (a i < i → a (i+1) ≤ a i+1) ∧ (i < a i → a i+1 ≤ a (i+1)))

def cornerCutOffset (a : ℕ → ℕ) (p : CornerGridVertex) : ℤ :=
  (cornerGridIndex p : ℤ) - (a (cornerGridLayer p) : ℤ)

private theorem cornerGridStep_offset_sign {a : ℕ → ℕ} (ha : IsCornerCut a)
    {p q : CornerGridVertex} (h : CornerGridStep p q) (hp : cornerCutOffset a p ≠ 0)
    (hq : cornerCutOffset a q ≠ 0) :
    cornerCutOffset a p < 0 ↔ cornerCutOffset a q < 0 := by
  unfold cornerCutOffset at hp hq ⊢
  rcases cornerGridStep_classify h with ⟨hl,hi⟩ | ⟨hl,hi⟩
  · rw [hl] at hq ⊢
    rcases hi with hi | hi <;> omega
  · rw [hl] at hq ⊢
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ha.2 (cornerGridLayer p)
    rcases hi with ⟨hb,he⟩ | ⟨hb,he⟩
    · constructor
      · omega
      · intro hn
        by_cases hlower : a (cornerGridLayer p) < cornerGridLayer p
        · have := h₃ hlower
          omega
        · omega
    · constructor
      · intro hn
        by_cases hupper : cornerGridLayer p < a (cornerGridLayer p)
        · have := h₄ hupper
          omega
        · omega
      · omega

/-- Off the selected sites, a nearest-neighbor edge never changes sides. -/
theorem cornerGridAdj_offset_sign {a : ℕ → ℕ} (ha : IsCornerCut a)
    {p q : CornerGridVertex} (h : CornerGridAdj p q) (hp : cornerCutOffset a p ≠ 0)
    (hq : cornerCutOffset a q ≠ 0) :
    cornerCutOffset a p < 0 ↔ cornerCutOffset a q < 0 := by
  rcases h with h | h
  · exact cornerGridStep_offset_sign ha h hp hq
  · exact (cornerGridStep_offset_sign ha h hq hp).symm

/-- No nearest-neighbor path off the selected cut vertices can join
a bottom-row vertex to a left-column vertex. -/
theorem cornerCut_separates_bottom_left {a : ℕ → ℕ} (ha : IsCornerCut a)
    (x y : ℕ) (hx : cornerCutOffset a (x,0) ≠ 0) :
    ¬ Relation.ReflTransGen
      (fun p q => CornerGridAdj p q ∧ cornerCutOffset a p ≠ 0 ∧ cornerCutOffset a q ≠ 0)
      (x,0) (0,y) := by
  have hx' : cornerCutOffset a (x,0) < 0 := by
    simp [cornerCutOffset, cornerGridIndex, cornerGridLayer] at hx ⊢
    omega
  have hy' : ¬cornerCutOffset a (0,y) < 0 := by
    have h : a y < cornerLayerWidth y := ha.1 y
    unfold cornerLayerWidth at h
    have hi : cornerGridIndex (0,y) = 2*y := by
      unfold cornerGridIndex
      split <;> omega
    simp only [cornerCutOffset, cornerGridLayer, max_eq_right (Nat.zero_le y), hi]
    omega
  have hpreserve {q : CornerGridVertex} (hp : Relation.ReflTransGen
      (fun p q => CornerGridAdj p q ∧ cornerCutOffset a p ≠ 0 ∧ cornerCutOffset a q ≠ 0)
      (x,0) q) : cornerCutOffset a q < 0 := by
    induction hp with
    | refl => exact hx'
    | tail _ h ih => exact (cornerGridAdj_offset_sign ha h.1 h.2.1 h.2.2).mp ih
  exact fun hp => hy' (hpreserve hp)

end IsingInAField
