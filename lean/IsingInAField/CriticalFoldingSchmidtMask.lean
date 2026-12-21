import IsingInAField.CriticalFoldingRankedFrame

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- Selecting any finite set of balanced Schmidt bonds yields a rank
bounded by the number kept, with exactly the discarded squared mass. -/
theorem criticalFolding_schmidt_mask
    {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] [DecidableEq P]
    (M : Matrix X Y ℂ) (U : Matrix X P ℂ) (V : Matrix P Y ℂ)
    (d : P → ℝ) (S : Finset P)
    (hM : M=U*V)
    (hU : Uᴴ*U=diagonal (fun i => (d i : ℂ)))
    (hV : V*Vᴴ=diagonal (fun i => (d i : ℂ))) :
    ∃ N : Matrix X Y ℂ, N.rank ≤ S.card ∧
      (∑ i, ∑ j, Complex.normSq ((M-N) i j)) = ∑ p ∈ Sᶜ, (d p)^2 := by
  classical
  let N : Matrix X Y ℂ :=
    U.submatrix id (Subtype.val : {i // i∈S}→P) *
      V.submatrix (Subtype.val : {i // i∈S}→P) id
  let e : {i // i∈Sᶜ} ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
  let U' := U.submatrix id e
  let V' := V.submatrix e id
  have hN : N.rank≤S.card := by
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe _)
  have hrem : M-N=U'*V' := by
    rw [hM]
    ext i j
    simp only [N,U',V',Matrix.sub_apply,Matrix.mul_apply,Matrix.submatrix_apply,id_eq]
    change (∑ p, U i p * V p j)-(∑ p : {i // i∈S}, U i p * V p j) =
      ∑ p : {i // i∈Sᶜ}, U i p * V p j
    change (∑ p, U i p * V p j) - (∑ p ∈ S.attach, U i p * V p j) =
      ∑ p ∈ Sᶜ.attach, U i p * V p j
    rw [Finset.sum_attach S (fun p => U i p*V p j),
      Finset.sum_attach Sᶜ (fun p => U i p*V p j)]
    apply sub_eq_iff_eq_add.mpr
    exact ((add_comm _ _).trans (Finset.sum_add_sum_compl S _)).symm
  have hU' : U'ᴴ*U'=diagonal (fun i => (d (e i) : ℂ)) := by
    rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hU]
    exact Matrix.submatrix_diagonal_embedding _ e
  have hV' : V'*V'ᴴ=diagonal (fun i => (d (e i) : ℂ)) := by
    rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hV]
    exact Matrix.submatrix_diagonal_embedding _ e
  refine ⟨N,hN,?_⟩
  rw [criticalFolding_balanced_mass _ U' V' _ hrem hU' hV', hU']
  let z := (fun i : {i // i∈Sᶜ} => (d (e i) : ℂ))
  have hdiag (i : {i // i∈Sᶜ}) :
      (∑ j, Complex.normSq (diagonal z i j))=(d (e i))^2 := by
    rw [Finset.sum_eq_single i]
    · simp [z, Complex.normSq_ofReal, pow_two]
    · intro j _ hj
      simp [Matrix.diagonal_apply,hj.symm]
    · simp
  change (∑ i, ∑ j, Complex.normSq (diagonal z i j)) = _
  simp_rw [hdiag]
  exact Finset.sum_attach Sᶜ (fun p => (d p)^2)

end CornerActualScan
end IsingInAField
