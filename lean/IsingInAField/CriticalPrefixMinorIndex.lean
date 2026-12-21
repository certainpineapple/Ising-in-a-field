import IsingInAField.CriticalPrefixCovariance

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Group all finite row subsets by their degree. This keeps the
column-subset type fixed inside each minor sum. -/
theorem critical_sum_columnSets_by_card {L : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ∀ k, CriticalColumnSet L k → M) :
    (∑ U : Finset (Fin L), f U.card ⟨U,rfl⟩) =
      ∑ k : Fin (L+1), ∑ U : CriticalColumnSet L k.val, f k.val U := by
  classical
  let c (U : Finset (Fin L)) : Fin (L+1) :=
    ⟨U.card,by simpa using Nat.lt_succ_iff.mpr (Finset.card_le_univ U)⟩
  let e : (Σ k : Fin (L+1), CriticalColumnSet L k.val) ≃ Finset (Fin L) :=
    (Equiv.sigmaCongrRight fun k =>
      Equiv.subtypeEquivRight (fun U : Finset (Fin L) => show U.card = k.val ↔ c U = k
        from ⟨(fun h => Fin.ext (show (c U).val = k.val from h)),
        (fun h => congrArg Fin.val h)⟩)).trans (Equiv.sigmaFiberEquiv c)
  rw [← Fintype.sum_sigma (fun p : Σ k : Fin (L+1), CriticalColumnSet L k.val =>
    f p.1.val p.2)]
  symm
  apply Fintype.sum_equiv e
  intro p
  rcases p with ⟨k, U, hU⟩
  dsimp only [e,Equiv.trans_apply,Equiv.sigmaCongrRight_apply,Equiv.sigmaFiberEquiv_apply,
    Equiv.subtypeEquivRight_apply]
  rcases k with ⟨k,hk⟩
  change U.card = k at hU
  subst k
  rfl

private def criticalPrefixEmbedding (m n : ℕ) : Fin m ↪ Fin (m+n) :=
  ⟨Fin.castAdd n,Fin.castAdd_injective m n⟩

noncomputable def criticalPrefixColumnSet {m k : ℕ} (n : ℕ) (U : CriticalColumnSet m k) :
    CriticalColumnSet (m+n) k :=
  ⟨U.val.map (criticalPrefixEmbedding m n),by rw [Finset.card_map,U.property]⟩

theorem criticalPrefixColumnSet_order {m k : ℕ} (n : ℕ) (U : CriticalColumnSet m k) (i : Fin k) :
    criticalColumnOrder (criticalPrefixColumnSet n U) i = Fin.castAdd n (criticalColumnOrder U i) := by
  have ha : (fun j => Fin.castAdd n (criticalColumnOrder U j)) =
      (criticalPrefixColumnSet n U).val.orderEmbOfFin (criticalPrefixColumnSet n U).property := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      refine Finset.mem_map.mpr ⟨criticalColumnOrder U j,?_,rfl⟩
      exact Finset.orderEmbOfFin_mem U.val U.property j
    · intro s t h
      change (criticalColumnOrder U s).val < (criticalColumnOrder U t).val
      exact (U.val.orderEmbOfFin U.property).strictMono h
  exact (congrFun ha i).symm

/-- Prefix-supported subsets are precisely the images of subsets of
the actual prefix indices, with the inherited order unchanged. -/
theorem criticalPrefixColumnSet_bij {m k : ℕ} (n : ℕ) :
    Function.Bijective (fun U : CriticalColumnSet m k =>
      (⟨criticalPrefixColumnSet n U,fun i hi =>
        let ⟨j,_,hj⟩ := Finset.mem_map.mp hi
        show i.val < m from hj ▸ j.isLt⟩ :
        {V : CriticalColumnSet (m+n) k // ∀ i ∈ V.val, i.val < m})) := by
  classical
  constructor
  · intro U V h
    apply Subtype.ext
    apply (Finset.map_injective _)
    exact congrArg (fun W : {V : CriticalColumnSet (m+n) k // ∀ i ∈ V.val, i.val < m} =>
      W.val.val) h
  · intro V
    let e := criticalPrefixEmbedding m n
    have he : ∀ i ∈ V.val.val, i ∈ Set.range e := by
      intro i hi
      exact ⟨⟨i.val,V.property i hi⟩,rfl⟩
    let U := V.val.val.preimage e e.injective.injOn
    have hu : U.map e = V.val.val := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_preimage.mp hj
      · intro hi
        obtain ⟨j,rfl⟩ := he i hi
        exact Finset.mem_map.mpr ⟨j,Finset.mem_preimage.mpr hi,rfl⟩
    have hk : U.card = k := by rw [← Finset.card_map e,hu,V.val.property]
    exact ⟨⟨U,hk⟩,Subtype.ext (Subtype.ext hu)⟩

end CornerActualScan
end IsingInAField
