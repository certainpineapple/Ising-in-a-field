import IsingInAField.CriticalFoldingIndexedSupports

open Matrix
namespace IsingInAField
namespace CornerActualScan

/-- The Euclidean left support after adjoining one basis bit. -/
noncomputable def criticalFoldingEuclideanExtend {m : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Bits m))) :
    Submodule ℂ (EuclideanSpace ℂ (Bits (m+1))) :=
  (criticalFoldingExtendSupport (criticalFoldingCoordinateSupport K)).comap
    (EuclideanSpace.equiv (Bits (m+1)) ℂ).toLinearEquiv.toLinearMap

theorem criticalFolding_indexedSupport_add {m n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Bits m))) :
    criticalFoldingIndexedSupport (L:=m+n) m (by omega) K =
      criticalFoldingPhysicalSupport (m:=m) (n:=n) K := by
  classical
  ext ψ
  rw [criticalFolding_indexedSupport_mem]
  change _ ↔ (criticalFoldingWordIso m n) ψ ∈ criticalFoldingBlockSupport K
  rw [criticalFoldingBlockSupport_mem]
  let e : Bits n ≃ Bits ((m+n)-m) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  have ha (b : Bits n) :
      (criticalFoldingCutAt (fun a => ψ a) m (by omega)).col (e b) =
        (EuclideanSpace.equiv (Bits m) ℂ)
          (criticalFoldingEuclideanColumn b ((criticalFoldingWordIso m n) ψ)) := by
    funext a
    change ψ (Fin.append a (b ∘ Fin.cast (by omega)) ∘ Fin.cast _) = ψ (Fin.append a b)
    rw [Fin.append_cast_right] <;> congr 1
  constructor
  · intro h b
    apply (criticalFolding_coordinate_mem K _).1
    rw [← ha]
    exact h (e b)
  · intro h b
    obtain ⟨c,rfl⟩ := e.surjective b
    rw [ha]
    exact (criticalFolding_coordinate_mem K _).2 (h c)

/-- The whole-chain projection from the preceding step is exactly
columnwise projection onto the current cut's extended old support,
not just projection into a larger ambient subspace. -/
theorem criticalFolding_indexedSupport_adjacent {m n : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Bits m))) :
    criticalFoldingIndexedSupport (L:=(m+1)+n) m (by omega) K =
      criticalFoldingPhysicalSupport (m:=m+1) (n:=n) (criticalFoldingEuclideanExtend K) := by
  classical
  ext ψ
  rw [criticalFolding_indexedSupport_mem]
  change _ ↔ (criticalFoldingWordIso (m+1) n) ψ ∈ criticalFoldingBlockSupport _
  rw [criticalFoldingBlockSupport_mem]
  let e : Bits (n+1) ≃ Bits (((m+1)+n)-m) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  have ha (b : Bits (n+1)) :
      (criticalFoldingCutAt (fun a => ψ a) m (by omega)).col (e b) =
        (criticalFoldingPrevCut (fun a => ψ a)).col b := by
    funext a
    change ψ (Fin.append a (b ∘ Fin.cast (by omega)) ∘ Fin.cast _) =
      ψ (Fin.append a b ∘ Fin.cast (Nat.succ_add_eq_add_succ m n))
    rw [Fin.append_cast_right] <;> congr 1
  have hb (b : Bits n) :
      (criticalFoldingEuclideanColumn b ((criticalFoldingWordIso (m+1) n) ψ) ∈
        criticalFoldingEuclideanExtend K) ↔
      (criticalCutCoefficients (m+1) n (fun a => ψ a)).col b ∈
        criticalFoldingExtendSupport (criticalFoldingCoordinateSupport K) := Iff.rfl
  simp_rw [hb]
  rw [criticalFolding_prefixSupport_extend]
  constructor
  · intro h b
    rw [← ha]
    exact h (e b)
  · intro h b
    obtain ⟨c,rfl⟩ := e.surjective b
    rw [ha]
    exact h c

end CornerActualScan
end IsingInAField
