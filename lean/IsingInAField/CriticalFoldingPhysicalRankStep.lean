import IsingInAField.CriticalFoldingAdjacentSupport
import IsingInAField.CriticalFoldingBlockRankChoice

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- A physical one-site truncation step: realize the projected original
approximant in a new support, preserve nesting, and keep its distance
bound in the original whole-chain norm. -/
theorem criticalFolding_physical_rank_step
    {L D m : ℕ} (hm : m+1≤L) (ψ : EuclideanSpace ℂ (Bits L))
    (K : Submodule ℂ (EuclideanSpace ℂ (Bits m))) (τ : ℝ)
    (T : Matrix (Bits (m+1)) (Bits (L-(m+1))) ℂ) (hT : T.rank≤D)
    (herr : (∑ a, ∑ b, Complex.normSq
      ((criticalFoldingCutAt (fun a => ψ a) (m+1) hm-T) a b))≤τ) :
    ∃ J : Submodule ℂ (EuclideanSpace ℂ (Bits (m+1))),
      Module.finrank ℂ J≤D ∧
      criticalFoldingIndexedSupport (m+1) hm J ≤
        criticalFoldingIndexedSupport m (by omega) K ∧
      ∃ a : EuclideanSpace ℂ (Bits L), ‖ψ-a‖^2≤τ ∧
        ((criticalFoldingIndexedSupport m (by omega) K).orthogonalProjection a).val
          ∈ criticalFoldingIndexedSupport (m+1) hm J := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  let e : Bits n ≃ Bits ((m+1+n)-(m+1)) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  let M := T.submatrix id e
  have hM : M.rank≤D := (Matrix.rank_submatrix T (Equiv.refl _) e).le.trans hT
  let H := criticalFoldingEuclideanExtend K
  obtain ⟨J,hJ,hJD,hmem⟩ := criticalFolding_block_rank_choice M D hM H
  let W := criticalFoldingWordIso (m+1) n
  let v : EuclideanSpace ℂ (Bits (m+1)×Bits n) := fun p => M p.1 p.2
  let a := W.symm v
  refine ⟨J,hJD,?_,a,?_,?_⟩
  · rw [criticalFolding_indexedSupport_add,criticalFolding_indexedSupport_adjacent]
    change _ ≤ (criticalFoldingBlockSupport H).comap W.toLinearMap
    intro φ hφ
    apply (criticalFoldingBlockSupport_mem H _).2
    exact fun b => hJ ((criticalFoldingBlockSupport_mem J (W φ)).1 hφ b)
  · rw [← W.norm_map,map_sub, W.apply_symm_apply,PiLp.norm_sq_eq_of_L2,
      Fintype.sum_prod_type]
    refine le_trans ?_ herr
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro b _
    rw [← e.sum_comp (fun c => Complex.normSq
      ((criticalFoldingCutAt (fun a => ψ a) (m+1) hm - T) b c))]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Complex.sq_norm]
    congr 2
    change ψ (Fin.append b c) - T b (e c) =
      ψ (Fin.append b (c ∘ Fin.cast (by omega)) ∘ Fin.cast _) - T b (e c)
    rw [Fin.append_cast_right] <;> congr 1
  · rw [criticalFolding_indexedSupport_adjacent,criticalFolding_indexedSupport_add]
    change W _ ∈ criticalFoldingBlockSupport J
    rw [criticalFolding_physical_projection_split]
    simpa only [W,a,LinearIsometryEquiv.apply_symm_apply,v] using hmem

end CornerActualScan
end IsingInAField
