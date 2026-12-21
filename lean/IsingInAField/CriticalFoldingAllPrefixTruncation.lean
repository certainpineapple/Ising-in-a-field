import IsingInAField.CriticalFoldingPhysicalRankStep
import IsingInAField.CriticalFoldingProjectionChain

open Matrix
open scoped BigOperators InnerProductSpace
namespace IsingInAField
namespace CornerActualScan

private noncomputable def criticalFolding_subspace_rank {i : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Bits i))) : ℕ := Module.finrank ℂ K

set_option maxHeartbeats 1400000 in
/-- Nested prefix projections produce a single normalized state satisfying
every rank constraint, with squared overlap loss bounded by the sum of
the original-prefix squared approximation errors. -/
theorem criticalFolding_allPrefix_truncation
    {L D : ℕ} (hD : 0<D) (ψ : EuclideanSpace ℂ (Bits L)) (hψ : ‖ψ‖=1) (τ : ℝ)
    (ht : (L : ℝ)*τ<1)
    (hA : ∀ i (hi : i≤L), ∃ T : Matrix (Bits i) (Bits (L-i)) ℂ, T.rank≤D ∧
      (∑ a, ∑ b, Complex.normSq ((criticalFoldingCutAt (fun a => ψ a) i hi - T) a b))≤τ) :
    ∃ φ : EuclideanSpace ℂ (Bits L), ‖φ‖=1 ∧
      (∀ i (hi : i≤L), (criticalFoldingCutAt (fun a => φ a) i hi).rank≤D) ∧
      1-(L : ℝ)*τ ≤ ‖⟪ψ,φ⟫_ℂ‖^2 := by
  classical
  have hstep (i : ℕ) (hi : i+1≤L) (K : Submodule ℂ (EuclideanSpace ℂ (Bits i))) :
      ∃ J : Submodule ℂ (EuclideanSpace ℂ (Bits (i+1))), Module.finrank ℂ J≤D ∧
        criticalFoldingIndexedSupport (i+1) hi J ≤ criticalFoldingIndexedSupport i (by omega) K ∧
        ∃ a : EuclideanSpace ℂ (Bits L), ‖ψ-a‖^2≤τ ∧
          ((criticalFoldingIndexedSupport i (by omega) K).orthogonalProjection a).val ∈
            criticalFoldingIndexedSupport (i+1) hi J := by
    obtain ⟨T,hT,he⟩ := hA (i+1) hi
    exact criticalFolding_physical_rank_step hi ψ K τ T hT he
  let K : (i : ℕ) → Submodule ℂ (EuclideanSpace ℂ (Bits i)) :=
    Nat.rec (motive := fun i => Submodule ℂ (EuclideanSpace ℂ (Bits i)))
      (⊤ : Submodule ℂ (EuclideanSpace ℂ (Bits 0))) (fun i K =>
      if hi : i+1≤L then Classical.choose (hstep i hi K) else ⊥)
  let P : ℕ → Submodule ℂ (EuclideanSpace ℂ (Bits L)) :=
    fun i => if hi : i≤L then criticalFoldingIndexedSupport i hi (K i) else ⊥
  have hP (i : ℕ) (hi : i≤L) : P i=criticalFoldingIndexedSupport i hi (K i) := dif_pos hi
  have hk (i : ℕ) (hi : i+1≤L) : K (i+1)=Classical.choose (hstep i hi (K i)) := dif_pos hi
  have hK0 : K 0 = (⊤ : Submodule ℂ (EuclideanSpace ℂ (Bits 0))) := rfl
  have hkn (i : ℕ) (hi : i≤L) : criticalFolding_subspace_rank (K i)≤D := by
    cases i with
    | zero =>
      rw [hK0]
      unfold criticalFolding_subspace_rank
      rw [finrank_top]
      simpa [finrank_euclideanSpace,Fintype.card_fun] using hD
    | succ i =>
      rw [hk i hi]
      exact (Classical.choose_spec (hstep i hi (K i))).1
  have hx0 : ψ∈P 0 := by
    rw [hP 0 (Nat.zero_le _),criticalFolding_indexedSupport_mem]
    intro b
    rw [hK0]
    unfold criticalFoldingCoordinateSupport
    rw [Submodule.map_top]
    exact ⟨(EuclideanSpace.equiv (Bits 0) ℂ).symm _,
      (EuclideanSpace.equiv (Bits 0) ℂ).apply_symm_apply _⟩
  have hnest (i : ℕ) (hi : i<L) : P (i+1)≤P i := by
    rw [hP (i+1) (by omega),hP i (by omega),hk i (by omega)]
    exact (Classical.choose_spec (hstep i (by omega) (K i))).2.1
  have happ (i : ℕ) (hi : i<L) : ∃ a : EuclideanSpace ℂ (Bits L),
      ‖ψ-a‖^2≤τ ∧ ((P i).orthogonalProjection a).val∈P (i+1) := by
    obtain ⟨a,ha,hmem⟩ := (Classical.choose_spec (hstep i (by omega) (K i))).2.2
    refine ⟨a,ha,?_⟩
    rw [hP i (by omega),hP (i+1) (by omega),hk i (by omega)]
    exact hmem
  haveI projectionFamily : ∀ i, (P i).HasOrthogonalProjection := by
    intro i
    letI : CompleteSpace (P i) := FiniteDimensional.complete ℂ (P i)
    exact Submodule.HasOrthogonalProjection.ofCompleteSpace (K := P i)
  obtain ⟨φ,hφ,hov⟩ := criticalFolding_projection_chain_overlap P L ψ hψ τ ht hx0 hnest happ
  refine ⟨φ,hφ,?_,hov⟩
  intro i hi
  have hle (j : ℕ) (hij : i≤j) (hj : j≤L) : P j≤P i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (hnest j (by omega)).trans (ih (by omega))
  have hφi : φ.val∈P i := hle L hi le_rfl φ.property
  rw [hP i hi] at hφi
  exact (criticalFolding_rank_le_of_column_support _
    (criticalFoldingCoordinateSupport (K i))
    ((criticalFolding_indexedSupport_mem i hi (K i) φ.val).1 hφi)).trans
      ((LinearEquiv.finrank_map_eq (EuclideanSpace.equiv (Bits i) ℂ).toLinearEquiv
        (K i)).le.trans (hkn i hi))

end CornerActualScan
end IsingInAField
