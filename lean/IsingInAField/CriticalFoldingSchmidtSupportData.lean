import IsingInAField.CriticalFoldingSchmidtFrame

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- The positive balanced Schmidt diagonal provides explicit one-sided
inverses, as required for the neighboring-cut gauge. -/
theorem criticalFolding_balanced_frame_inverses {X Y P : Type*}
    [Fintype X] [Fintype Y] [Fintype P] [DecidableEq P]
    (U : Matrix X P ℂ) (V : Matrix P Y ℂ) (s : P→ℝ) (hs : ∀ i, 0<s i)
    (hU : Uᴴ*U=diagonal (fun i => (s i : ℂ)))
    (hV : V*Vᴴ=diagonal (fun i => (s i : ℂ))) :
    ∃ (L : Matrix P X ℂ) (R : Matrix Y P ℂ), L*U=1 ∧ V*R=1 := by
  let invS := diagonal (fun i => (s i : ℂ)⁻¹)
  refine ⟨invS*Uᴴ,Vᴴ*invS,?_,?_⟩
  · rw [Matrix.mul_assoc,hU,show invS=diagonal (fun i => (s i : ℂ)⁻¹) from rfl,
      Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg diagonal
    funext i
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hs i).ne')
  · rw [← Matrix.mul_assoc,hV,show invS=diagonal (fun i => (s i : ℂ)⁻¹) from rfl,
      Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg diagonal
    funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hs i).ne')

/-- The number of retained nonzero Schmidt directions below is the actual
coefficient rank, with exact exclusion of zero eigenvalues. -/
theorem criticalFolding_schmidt_support_card {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix X Y ℂ) :
    let H := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian
    Fintype.card {i : X // H.eigenvalues i≠0}=M.rank := by
  classical
  dsimp only
  let H := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian
  let U : Matrix X X ℂ := H.eigenvectorUnitary
  let d := H.eigenvalues
  let D := diagonal (fun i => (d i : ℂ))
  have hU : Uᴴ*U=1 := by
    simpa only [U,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self H.eigenvectorUnitary
  have hl : M*Mᴴ=U*D*Uᴴ := H.spectral_theorem
  have hr : Uᴴ*(M*Mᴴ)*U=D := H.star_mul_self_mul_eq_diagonal
  have hRank : D.rank=(M*Mᴴ).rank := by
    exact le_antisymm
      (hr ▸ ((Matrix.rank_mul_le_left (Uᴴ*(M*Mᴴ)) U).trans
        (Matrix.rank_mul_le_right Uᴴ (M*Mᴴ))))
      (hl ▸ ((Matrix.rank_mul_le_left (U*D) Uᴴ).trans (Matrix.rank_mul_le_right U D)))
  have hcard : D.rank=Fintype.card {i : X // d i≠0} := by
    unfold D
    rw [Matrix.rank_diagonal]
    exact Fintype.card_congr
      { toFun := fun i => ⟨i.val,Complex.ofReal_ne_zero.mp i.property⟩
        invFun := fun i => ⟨i.val,Complex.ofReal_ne_zero.mpr i.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hcard,hRank,Matrix.rank_self_mul_conjTranspose]

end CornerActualScan
end IsingInAField
