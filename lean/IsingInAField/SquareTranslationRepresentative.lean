import IsingInAField.SquareTranslation
import Mathlib.Data.Finset.Max

namespace IsingInAField

private def topRowHeight (S : Finset LatticeVertex) (hS : S.Nonempty) : ℤ :=
  (S.image Prod.snd).max' (hS.image Prod.snd)

private def topRow (S : Finset LatticeVertex) (hS : S.Nonempty) :
    Finset LatticeVertex :=
  S.filter fun v => v.2 = topRowHeight S hS

private theorem topRow_nonempty (S : Finset LatticeVertex) (hS : S.Nonempty) :
    (topRow S hS).Nonempty := by
  obtain ⟨v, hv, hcoord⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (S.image Prod.snd) (hS.image Prod.snd))
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, hcoord⟩⟩

/-- The rightmost point in the highest occupied row of a nonempty support. -/
def squareSupportAnchor (S : Finset LatticeVertex) (hS : S.Nonempty) : LatticeVertex :=
  (((topRow S hS).image Prod.fst).max' ((topRow_nonempty S hS).image Prod.fst),
    topRowHeight S hS)

theorem squareSupportAnchor_mem (S : Finset LatticeVertex) (hS : S.Nonempty) :
    squareSupportAnchor S hS ∈ S := by
  obtain ⟨v, hv, hcoord⟩ := Finset.mem_image.mp
    (Finset.max'_mem ((topRow S hS).image Prod.fst) ((topRow_nonempty S hS).image Prod.fst))
  obtain ⟨hmem, hy⟩ := Finset.mem_filter.mp hv
  have heq : v = squareSupportAnchor S hS := Prod.ext hcoord hy
  rwa [heq] at hmem

theorem le_squareSupportAnchor_row (S : Finset LatticeVertex) (hS : S.Nonempty)
    {v : LatticeVertex} (hv : v ∈ S) : v.2 ≤ (squareSupportAnchor S hS).2 :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd hv)

theorem le_squareSupportAnchor_col (S : Finset LatticeVertex) (hS : S.Nonempty)
    {v : LatticeVertex} (hv : v ∈ S) (hy : v.2 = (squareSupportAnchor S hS).2) :
    v.1 ≤ (squareSupportAnchor S hS).1 :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst
    (show v ∈ topRow S hS from Finset.mem_filter.mpr ⟨hv, hy⟩))

theorem squareSupportAnchor_unique (S : Finset LatticeVertex) (hS : S.Nonempty)
    {a : LatticeVertex} (ha : a ∈ S)
    (hrow : ∀ v ∈ S, v.2 ≤ a.2)
    (hcol : ∀ v ∈ S, v.2 = a.2 → v.1 ≤ a.1) :
    squareSupportAnchor S hS = a := by
  have hmem := squareSupportAnchor_mem S hS
  have hy := le_antisymm (hrow _ hmem) (le_squareSupportAnchor_row S hS ha)
  exact Prod.ext
    (le_antisymm (hcol _ hmem hy) (le_squareSupportAnchor_col S hS ha hy.symm))
    hy

/-- Translating the support translates its highest-row rightmost point. -/
theorem squareSupportAnchor_translate (S : Finset LatticeVertex) (hS : S.Nonempty)
    (t : LatticeVertex) :
    squareSupportAnchor (S.image (squareTranslate t)) (hS.image (squareTranslate t)) =
      squareTranslate t (squareSupportAnchor S hS) := by
  apply squareSupportAnchor_unique
  · exact Finset.mem_image_of_mem _ (squareSupportAnchor_mem S hS)
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact add_le_add_right (le_squareSupportAnchor_row S hS hw) t.2
  · intro v hv hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    change w.2 + t.2 = (squareSupportAnchor S hS).2 + t.2 at hy
    exact add_le_add_right (le_squareSupportAnchor_col S hS hw (add_right_cancel hy)) t.1

end IsingInAField
