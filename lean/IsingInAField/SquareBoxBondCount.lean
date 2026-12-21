import IsingInAField.TranslationClassLogContribution
import Mathlib.Data.Int.Interval

namespace IsingInAField

private theorem interval_card (L : ℤ) (hL : 0 < L) :
    (Finset.Icc (0 : ℤ) (L - 1)).card = L.toNat := by
  rw [Int.card_Icc]
  omega

private theorem leftStarts_eq (L : ℤ) (hL : 0 < L) :
    squareBox L ∪ (squareBox L).image left = Finset.Icc (-1) (L - 1) ×ˢ Finset.Icc 0 (L - 1) := by
  ext v
  simp only [squareBox, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro (hv | ⟨w, hw, rfl⟩)
    · omega
    · dsimp [left]
      omega
  · intro hv
    by_cases h : 0 ≤ v.1
    · exact Or.inl (by omega)
    · right
      refine ⟨(v.1 + 1, v.2), ?_, ?_⟩
      · dsimp
        omega
      · apply Prod.ext
        · dsimp [left]
          omega
        · rfl

private theorem downStarts_eq (L : ℤ) (hL : 0 < L) :
    squareBox L ∪ (squareBox L).image down = Finset.Icc 0 (L - 1) ×ˢ Finset.Icc (-1) (L - 1) := by
  ext v
  simp only [squareBox, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro (hv | ⟨w, hw, rfl⟩)
    · omega
    · dsimp [down]
      omega
  · intro hv
    by_cases h : 0 ≤ v.2
    · exact Or.inl (by omega)
    · right
      refine ⟨(v.1, v.2 + 1), ?_, ?_⟩
      · dsimp
        omega
      · apply Prod.ext
        · rfl
        · dsimp [down]
          omega

private theorem rightEdge_injective : Function.Injective rightEdge :=
  fun _ _ h => congrArg Prod.fst h

private theorem upEdge_injective : Function.Injective upEdge :=
  fun _ _ h => congrArg Prod.fst h

private theorem right_up_images_disjoint (A B : Finset LatticeVertex) :
    Disjoint (A.image rightEdge) (B.image upEdge) := by
  apply Finset.disjoint_left.mpr
  intro e heA heB
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp heA
  obtain ⟨v, _, he⟩ := Finset.mem_image.mp heB
  have huv : v = u := congrArg Prod.fst he
  subst v
  have hx := congrArg (fun e : LatticeVertex × LatticeVertex => e.2.1) he
  change u.1 = u.1 + 1 at hx
  omega

/-- The square box has exactly `2 * L * (L + 1)` bonds when exterior bonds
are retained. -/
theorem squareBox_squareEdges_card (L : ℤ) (hL : 0 < L) :
    (squareEdges (squareBox L)).card = 2 * L.toNat * (L.toNat + 1) := by
  rw [squareEdges, Finset.card_union_of_disjoint (right_up_images_disjoint _ _),
    Finset.card_image_of_injective _ rightEdge_injective,
    Finset.card_image_of_injective _ upEdge_injective, leftStarts_eq L hL, downStarts_eq L hL,
    Finset.card_product, Finset.card_product, interval_card L hL]
  have hlong : (Finset.Icc (-1 : ℤ) (L - 1)).card = L.toNat + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hlong]
  ring

private theorem rightEdgeInternalStarts_eq (L : ℤ) (hL : 0 < L) :
    ((squareBox L ∪ (squareBox L).image left).filter
      (fun v => (rightEdge v).1 ∈ squareBox L ∧ (rightEdge v).2 ∈ squareBox L)) =
    Finset.Icc 0 (L - 2) ×ˢ Finset.Icc 0 (L - 1) := by
  rw [leftStarts_eq L hL]
  ext v
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_squareBox_iff, rightEdge]
  omega

private theorem upEdgeInternalStarts_eq (L : ℤ) (hL : 0 < L) :
    ((squareBox L ∪ (squareBox L).image down).filter
      (fun v => (upEdge v).1 ∈ squareBox L ∧ (upEdge v).2 ∈ squareBox L)) =
    Finset.Icc 0 (L - 1) ×ˢ Finset.Icc 0 (L - 2) := by
  rw [downStarts_eq L hL]
  ext v
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_squareBox_iff, upEdge]
  omega

/-- The square box has `2 * L * (L - 1)` bonds with both endpoints inside. -/
theorem squareBox_internalEdges_card (L : ℤ) (hL : 0 < L) :
    (internalEdges (squareEdges (squareBox L)) (squareBox L)).card =
      2 * L.toNat * (L.toNat - 1) := by
  rw [internalEdges, squareEdges, Finset.filter_union, Finset.filter_image, Finset.filter_image,
    Finset.card_union_of_disjoint (right_up_images_disjoint _ _),
    Finset.card_image_of_injective _ rightEdge_injective,
    Finset.card_image_of_injective _ upEdge_injective,
    rightEdgeInternalStarts_eq L hL, upEdgeInternalStarts_eq L hL,
    Finset.card_product, Finset.card_product, interval_card L hL]
  have hshort : (Finset.Icc (0 : ℤ) (L - 2)).card = L.toNat - 1 := by
    rw [Int.card_Icc]
    omega
  rw [hshort]
  ring

/-- The difference consists of `4 * L` bonds from the box to its exterior. -/
theorem squareBox_exteriorEdges_card (L : ℤ) (hL : 0 < L) :
    (squareEdges (squareBox L)).card -
      (internalEdges (squareEdges (squareBox L)) (squareBox L)).card = 4 * L.toNat := by
  rw [squareBox_squareEdges_card L hL, squareBox_internalEdges_card L hL]
  have h : L.toNat - 1 + 2 = L.toNat + 1 := by omega
  have hm := congrArg (fun m : ℕ => 2 * L.toNat * m) h
  change 2 * L.toNat * (L.toNat - 1 + 2) = 2 * L.toNat * (L.toNat + 1) at hm
  rw [Nat.mul_add] at hm
  omega

end IsingInAField
