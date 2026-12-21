import IsingInAField.CornerActualScan

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N m : ℕ} {K : Type*} [CommRing K]

/-- A bit string held fixed throughout the physical scan induces one
spin per layer. The product of its diagonal updates and initial weight is
the true weight of that single spin configuration. -/
theorem physicalScan_constantBitString_weight (p : Fin (m+1) → ℕ → ℕ)
    (h₀ : p 0 = cornerBottomCut N) (h₁ : p (Fin.last m) = cornerLeftCut N)
    (hp : ∀ t, IsCornerCut (p t))
    (hs : ∀ t : Fin m, CornerFiniteMove N (p t.castSucc) (p t.succ))
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K) (s : Bits N) :
    let σ (v : V N) := s ⟨cornerGridLayer (finiteCornerVal v),max_lt v.1.isLt v.2.isLt⟩
    eval (fun _ => 1) (physicalScanInitial site edge s) *
      (∏ t : Fin m, eval (fun _ => 1) (physicalScanStep (p t.castSucc) (p t.succ) site edge s s)) =
      (∏ v : V N, site v (σ v)) * ∏ e ∈ CornerPhysical.edges N, edge e.1 e.2 (σ e.1) (σ e.2) := by
  dsimp only
  let σ (v : V N) := s ⟨cornerGridLayer (finiteCornerVal v),max_lt v.1.isLt v.2.isLt⟩
  change _ = (∏ v : V N, site v (σ v)) * ∏ e ∈ CornerPhysical.edges N, edge e.1 e.2 (σ e.1) (σ e.2)
  have hrow {a : ℕ → ℕ} (ha : IsCornerCut a) :
      (fun i => σ (finiteCornerCutPoint ha i)) = s := by
    funext i
    change s ⟨cornerGridLayer (finiteCornerVal (finiteCornerCutPoint ha i)),_⟩ = s i
    congr 1
    apply Fin.ext
    change cornerGridLayer (finiteCornerVal (finiteCornerCutPoint ha i)) = i.val
    rw [finiteCornerVal_cutPoint]
    exact (cornerLayerVertex_coordinates _ _ (ha.1 _)).1
  have h := physicalScan_charge_product p h₀ h₁ hp hs site edge σ
  change physicalScanInitial site edge (fun i => σ (finiteCornerCutPoint (h₀ ▸ hp 0) i)) *
      (∏ t : Fin m, physicalScanStep (p t.castSucc) (p t.succ) site edge
        (fun i => σ (finiteCornerCutPoint (hp t.castSucc) i))
        (fun i => σ (finiteCornerCutPoint (hp t.succ) i))) =
      (∏ v : V N, CornerSeparated.siteActivity v (site v (σ v)) (σ v)) *
      ∏ e ∈ CornerPhysical.edges N, C (edge e.1 e.2 (σ e.1) (σ e.2)) at h
  simp_rw [hrow] at h
  have heval (v : V N) :
      eval (fun _ => 1) (CornerSeparated.siteActivity v (site v (σ v)) (σ v)) =
        site v (σ v) := by
    by_cases hv : σ v = true <;> simp [CornerSeparated.siteActivity,hv]
  simpa only [map_mul,map_prod,heval,eval_C] using congrArg (eval (fun _ => 1)) h

end CornerActualScan
end IsingInAField
