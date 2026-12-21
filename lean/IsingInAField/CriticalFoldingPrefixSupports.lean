import IsingInAField.CriticalFoldingPhysicalGauge

open Matrix
namespace IsingInAField
namespace CornerActualScan

/-- Extend a prefix support by a one-site tensor factor. In coordinates,
both slices at the new bit must belong to the old support. -/
noncomputable def criticalFoldingExtendSupport {m : ℕ} (K : Submodule ℂ (Bits m → ℂ)) :
    Submodule ℂ (Bits (m+1)→ℂ) :=
  ⨅ b : Bool, K.comap
    ({ toFun := fun f a => f (Fin.snoc a b)
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } :
      (Bits (m+1)→ℂ) →ₗ[ℂ] (Bits m→ℂ))

theorem criticalFolding_memExtendSupport {m : ℕ} (K : Submodule ℂ (Bits m → ℂ))
    (f : Bits (m+1)→ℂ) :
    f ∈ criticalFoldingExtendSupport K ↔ ∀ b : Bool, (fun a => f (Fin.snoc a b)) ∈ K := by
  unfold criticalFoldingExtendSupport
  simp only [Submodule.mem_iInf,Submodule.mem_comap,LinearMap.coe_mk,AddHom.coe_mk]

/-- Simultaneous column membership at successive physical prefix cuts
uses the *original* word order on both cuts. -/
theorem criticalFolding_prefixSupport_extend {m n : ℕ}
    (φ : Bits ((m+1)+n)→ℂ) (K : Submodule ℂ (Bits m→ℂ)) :
    (∀ c, (criticalCutCoefficients (m+1) n φ).col c ∈ criticalFoldingExtendSupport K) ↔
      (∀ b, (criticalFoldingPrevCut φ).col b ∈ K) := by
  constructor
  · intro h b
    obtain ⟨⟨s,c⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective b
    have h' := (criticalFolding_memExtendSupport K _).mp (h c) s
    convert h' using 1
    funext a
    exact criticalFolding_cut_word_match φ a c s
  · intro h c
    apply (criticalFolding_memExtendSupport K _).2
    intro s
    have h' := h (Fin.cons s c)
    convert h' using 1
    funext a
    exact (criticalFolding_cut_word_match φ a c s).symm

/-- A rank-D approximation can be identified by the dimension of its
left column support; no spectral ordering hypothesis is needed here. -/
theorem criticalFolding_rank_le_of_column_support
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix X Y ℂ) (K : Submodule ℂ (X→ℂ))
    (h : ∀ y, A.col y ∈ K) :
    A.rank ≤ Module.finrank ℂ K := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact h y

/-- Projecting the columns of an original rank-D approximant into the
previous (extended) left support yields a new contained support of
dimension at most D. This is the finite-rank choice needed by nested
projection; no optimality claim for the projected approximant is used. -/
theorem criticalFolding_projected_approx_support
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix X Y ℂ) (D : ℕ) (hA : A.rank≤D)
    (H : Submodule ℂ (X→ℂ)) (P : (X→ℂ)→ₗ[ℂ](X→ℂ))
    (hP : ∀ v, P v ∈ H) :
    ∃ K : Submodule ℂ (X→ℂ), K≤H ∧ Module.finrank ℂ K≤D ∧
      ∀ y, P (A.col y)∈K := by
  let U := Submodule.span ℂ (Set.range A.col)
  refine ⟨U.map P,?_,?_,?_⟩
  · rintro v ⟨w,_,rfl⟩
    exact hP w
  · have h := Submodule.finrank_map_le P U
    rw [show Module.finrank ℂ U=A.rank from (Matrix.rank_eq_finrank_span_cols _).symm] at h
    exact h.trans hA
  · intro y
    exact ⟨A.col y,Submodule.subset_span ⟨y,rfl⟩,rfl⟩

end CornerActualScan
end IsingInAField
