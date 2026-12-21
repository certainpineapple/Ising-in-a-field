import IsingInAField.CriticalFoldingPhysicalSupportNesting
import IsingInAField.CriticalFoldingCutFamily

open Matrix
namespace IsingInAField
namespace CornerActualScan

/-- A common whole-chain Hilbert space for all left support projections. -/
noncomputable def criticalFoldingIndexedSupport {L : ℕ} (i : ℕ) (hi : i≤L)
    (K : Submodule ℂ (EuclideanSpace ℂ (Bits i))) : Submodule ℂ (EuclideanSpace ℂ (Bits L)) :=
  ⨅ b : Bits (L-i), K.comap
    ({ toFun := fun x a => x (Fin.append a b ∘ Fin.cast (Nat.add_sub_of_le hi).symm)
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } :
      EuclideanSpace ℂ (Bits L) →ₗ[ℂ] EuclideanSpace ℂ (Bits i))

theorem criticalFolding_indexedSupport_mem {L : ℕ} (i : ℕ) (hi : i≤L)
    (K : Submodule ℂ (EuclideanSpace ℂ (Bits i)))
    (x : EuclideanSpace ℂ (Bits L)) :
    x ∈ criticalFoldingIndexedSupport i hi K ↔
      ∀ b, (criticalFoldingCutAt (fun a => x a) i hi).col b ∈
        criticalFoldingCoordinateSupport K := by
  simp only [criticalFoldingIndexedSupport,Submodule.mem_iInf,Submodule.mem_comap,
    LinearMap.coe_mk,AddHom.coe_mk]
  constructor
  · intro h b
    exact (criticalFolding_coordinate_mem K _).2 (h b)
  · intro h b
    exact (criticalFolding_coordinate_mem K _).1 (h b)

theorem criticalFolding_indexedSupport_nested {L : ℕ} (i : ℕ) (hi : i+1≤L)
    (K : Submodule ℂ (EuclideanSpace ℂ (Bits i)))
    (H : Submodule ℂ (EuclideanSpace ℂ (Bits (i+1))))
    (hH : criticalFoldingCoordinateSupport H ≤
      criticalFoldingExtendSupport (criticalFoldingCoordinateSupport K)) :
    criticalFoldingIndexedSupport (i+1) hi H ≤
      criticalFoldingIndexedSupport i (by omega) K := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  intro ψ hψ
  have ht := (criticalFolding_indexedSupport_mem _ _ H ψ).1 hψ
  have hmain : ψ ∈ criticalFoldingPhysicalSupport (m:=i+1) (n:=n) H := by
    apply (criticalFoldingBlockSupport_mem H _).2
    intro b
    apply (criticalFolding_coordinate_mem H _).1
    let e : Bits n ≃ Bits ((i+1+n)-(i+1)) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
    have halign : (criticalFoldingCutAt (fun a => ψ a) (i+1) (by omega)).col (e b) =
        (EuclideanSpace.equiv (Bits (i+1)) ℂ)
          (criticalFoldingEuclideanColumn b ((criticalFoldingWordIso (i+1) n) ψ)) := by
      funext a
      change ψ (Fin.append a (e b) ∘ Fin.cast (Nat.add_sub_of_le (show (i + 1 ≤ i + 1 + n) from by omega)).symm) =
        ψ (Fin.append a b)
      have hb : e b = b ∘ Fin.cast (by omega) := rfl
      rw [hb,Fin.append_cast_right]
      congr 1
    exact halign ▸ ht (e b)
  have hp := criticalFolding_physical_support_nesting K H hH ψ hmain
  apply (criticalFolding_indexedSupport_mem _ _ K ψ).2
  intro b
  let e : Bits (n+1) ≃ Bits ((i+1+n)-i) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  obtain ⟨c,rfl⟩ := e.surjective b
  have hcol : (criticalFoldingCutAt (fun a => ψ a) i (by omega)).col (e c) =
      (criticalFoldingPrevCut (fun a => ψ a)).col c := by
    funext a
    change ψ (Fin.append a (e c) ∘ Fin.cast (Nat.add_sub_of_le (show (i ≤ i + 1 + n) from by omega)).symm) =
      ψ (Fin.append a c ∘ Fin.cast (Nat.succ_add_eq_add_succ i n))
    have hc : e c = c ∘ Fin.cast (by omega) := rfl
    rw [hc,Fin.append_cast_right]
    congr 1
  rw [hcol]
  exact hp c

end CornerActualScan
end IsingInAField
