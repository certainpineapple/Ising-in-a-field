import IsingInAField.CriticalFoldingPhysicalProjection
import IsingInAField.CriticalFoldingPrefixSupports

open Matrix
open scoped InnerProductSpace
namespace IsingInAField
namespace CornerActualScan

/-- The coordinate image of a Euclidean left support, used only to
compare bit slices; the actual projection remains Euclidean. -/
noncomputable def criticalFoldingCoordinateSupport {X : Type*} [Fintype X]
    (K : Submodule ℂ (EuclideanSpace ℂ X)) : Submodule ℂ (X→ℂ) :=
  K.map ((EuclideanSpace.equiv X ℂ).toLinearEquiv.toLinearMap)

theorem criticalFolding_coordinate_mem {X : Type*} [Fintype X]
    (K : Submodule ℂ (EuclideanSpace ℂ X)) (v : EuclideanSpace ℂ X) :
    (EuclideanSpace.equiv X ℂ) v ∈ criticalFoldingCoordinateSupport K ↔ v∈K := by
  constructor
  · rintro ⟨u,hu,huv⟩
    have he : u=v := (EuclideanSpace.equiv X ℂ).injective huv
    simpa only [he] using hu
  · intro hv
    exact ⟨v,hv,rfl⟩

/-- In the actual physical indexing, moving a site to the left only
extends the old support by that physical bit; any smaller left support
therefore gives a nested whole-state subspace. -/
theorem criticalFolding_physical_support_nesting {m n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Bits m)))
    (H : Submodule ℂ (EuclideanSpace ℂ (Bits (m+1))))
    (hH : criticalFoldingCoordinateSupport H ≤
      criticalFoldingExtendSupport (criticalFoldingCoordinateSupport K))
    (ψ : EuclideanSpace ℂ (Bits ((m+1)+n)))
    (hψ : ψ ∈ criticalFoldingPhysicalSupport (m:=m+1) (n:=n) H) :
    ∀ b : Bits (n+1), (criticalFoldingPrevCut (fun a => ψ a)).col b ∈
      criticalFoldingCoordinateSupport K := by
  apply (criticalFolding_prefixSupport_extend (fun a => ψ a)
    (criticalFoldingCoordinateSupport K)).mp
  intro c
  apply hH
  apply (criticalFolding_coordinate_mem H _).2
  have hp := (criticalFoldingBlockSupport_mem H ((criticalFoldingWordIso (m+1) n) ψ)).mp hψ c
  exact hp

end CornerActualScan
end IsingInAField
