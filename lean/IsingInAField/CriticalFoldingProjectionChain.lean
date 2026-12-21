import IsingInAField.CriticalFoldingProjectionAccumulation

open scoped InnerProductSpace
namespace IsingInAField
namespace CornerActualScan

/-- The abstract nested-support route to the manuscript's retained
overlap: each successor contains the previous projection of an original
approximant. Only the actual finite-dimensional support construction is
left outside this lemma. -/
theorem criticalFolding_projection_chain_overlap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : ℕ → Submodule ℂ E) [∀ i, (K i).HasOrthogonalProjection]
    (L : ℕ) (x : E) (hx : ‖x‖=1) (t : ℝ) (ht : (L : ℝ)*t<1)
    (h0 : x∈K 0)
    (hnest : ∀ i<L, K (i+1)≤K i)
    (happrox : ∀ i<L, ∃ a : E, ‖x-a‖^2≤t ∧ ((K i).orthogonalProjection a).val∈K (i+1)) :
    ∃ φ : K L, ‖φ.val‖=1 ∧ 1-(L : ℝ)*t≤‖⟪x,φ.val⟫_ℂ‖^2 := by
  let p (i : ℕ) := ‖((K i).orthogonalProjection x).val‖^2
  have hp0 : p 0=1 := by
    dsimp only [p]
    rw [Submodule.orthogonalProjection_eq_self_iff.mpr h0,hx,one_pow]
  have hstep (i : ℕ) (hi : i<L) : p i-p (i+1)≤t := by
    obtain ⟨a,ha,hmem⟩ := happrox i hi
    exact (criticalFolding_nested_projection_loss (hnest i hi) x a hmem).trans ha
  have hm := criticalFolding_projection_loss_telescopes L p t hstep
  rw [hp0] at hm
  have hret : 1-(L : ℝ)*t≤p L := by linarith
  have hpos : 0<‖((K L).orthogonalProjection x).val‖ := by
    exact lt_of_le_of_ne (norm_nonneg _) (fun hz => by
      have hpos' := sub_pos.mpr ht
      have hz' : p L=0 := by dsimp [p]; rw [← hz]; norm_num
      linarith only [hret,hpos',hz'])
  obtain ⟨hφ,hov,hmem⟩ := criticalFolding_projection_normalized_overlap (K L) x hpos
  exact ⟨⟨_,hmem⟩,hφ,hret.trans_eq hov.symm⟩

end CornerActualScan
end IsingInAField
