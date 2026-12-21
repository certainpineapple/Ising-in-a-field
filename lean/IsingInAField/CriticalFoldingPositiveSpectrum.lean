import IsingInAField.CriticalFoldingKraus

open Matrix
open scoped ComplexOrder BigOperators Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_hermitian_nonzero_quadratic {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    {X : Matrix I I ℂ} (hX : X.IsHermitian) (h0 : X≠0) :
    ∃ v : I → ℂ, (dotProduct (star v) (X.mulVec v)).re ≠ 0 := by
  classical
  let d := hX.eigenvalues
  have ha : ∃ i, d i ≠ 0 := by
    by_contra! h
    apply h0
    have he : (RCLike.ofReal ∘ d : I → ℂ)=(fun _ => 0) := by
      ext i
      simp [h i]
    rw [hX.spectral_theorem]
    change _ * diagonal (RCLike.ofReal ∘ d : I → ℂ) * _ = _
    rw [he,Matrix.diagonal_zero,mul_zero,zero_mul]
  obtain ⟨i,hi⟩ := ha
  let v : I → ℂ := ⇑(hX.eigenvectorBasis i)
  refine ⟨v,?_⟩
  change RCLike.re (dotProduct (star v) (X.mulVec v)) ≠ 0
  rw [← hX.eigenvalues_eq i]
  exact hi

/-- A positive complex-linear transfer preserving adjoints and fixing
a strictly positive diagonal has no real eigenvalue above one. -/
theorem criticalFolding_fixed_eigenvalue_le_one {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (d : I → ℝ) (hd : ∀ i, 0<d i)
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hF : ∀ X, X.PosSemidef → (F X).PosSemidef)
    (hstar : ∀ X, F Xᴴ = (F X)ᴴ)
    (hS : F (diagonal fun i => (d i : ℂ)) = diagonal fun i => (d i : ℂ))
    (X : Matrix I I ℂ) (hX : X≠0)
    (r : ℝ) (hE : F X=(r : ℂ) • X) : r≤1 := by
  have hE' : F Xᴴ = (r : ℂ) • Xᴴ := by
    rw [hstar,hE,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal]
  let Y := X+Xᴴ
  let Z := Complex.I • (X-Xᴴ)
  have hY : Y.IsHermitian := isHermitian_add_transpose_self X
  have hZ : Z.IsHermitian := by
    change (Complex.I • (X-Xᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have htest (V : Matrix I I ℂ) (hV : V.IsHermitian) (hV0 : V≠0)
      (hEV : F V=(r : ℂ) • V) : r≤1 := by
    obtain ⟨v,hv⟩ := criticalFolding_hermitian_nonzero_quadratic hV hV0
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · have hneg' : 0 < (dotProduct (star v) ((-V).mulVec v)).re := by
        rw [Matrix.neg_mulVec,dotProduct_neg,Complex.neg_re]
        linarith
      exact criticalFolding_positive_fixed_no_expansion d hd F hF hS (-V) hV.neg v hneg' r
        (by rw [map_neg,hEV,smul_neg])
    · exact criticalFolding_positive_fixed_no_expansion d hd F hF hS V hV v hpos r hEV
  by_cases hY0 : Y=0
  · have hZ0 : Z≠0 := by
      intro h
      have hminus : X-Xᴴ=0 := (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
      have he : X=Xᴴ := sub_eq_zero.mp hminus
      change X+Xᴴ=0 at hY0
      rw [← he,← two_smul ℂ] at hY0
      exact hX ((smul_eq_zero.mp hY0).resolve_left (by norm_num))
    apply htest Z hZ hZ0
    dsimp [Z]
    rw [map_smul,map_sub,hE,hE',← smul_sub,smul_comm]
    rfl
  · apply htest Y hY hY0
    dsimp [Y]
    rw [map_add,hE,hE',smul_add]
    rfl

set_option maxHeartbeats 600000 in
/-- Every eigenvalue of the local Hilbert--Schmidt Gram transfer is
at most one in the balanced positive-diagonal gauge. -/
theorem criticalFolding_balanced_gram_eigenvalues_le {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty J]
    (A : Bool → Matrix I J ℂ) (d : J → ℝ) (e : I → ℝ) (hd : ∀ i, 0<d i)
    (hF : criticalFoldingKraus A (diagonal fun i => (d i : ℂ)) = diagonal fun i => (e i : ℂ))
    (hR : criticalFoldingKraus (fun a => (A a)ᴴ) (diagonal fun i => (e i : ℂ)) =
      diagonal fun i => (d i : ℂ)) :
    ∀ i, (Matrix.posSemidef_conjTranspose_mul_self (criticalFoldingE A)).isHermitian.eigenvalues i ≤ 1 := by
  classical
  let E := criticalFoldingE A
  let K := criticalFoldingKraus A
  let R := criticalFoldingKraus (fun a => (A a)ᴴ)
  let F := R.comp K
  let H := (Matrix.posSemidef_conjTranspose_mul_self E).isHermitian
  intro i
  let r := H.eigenvalues i
  let v : J×J → ℂ := ⇑(H.eigenvectorBasis i)
  let X : Matrix J J ℂ := Matrix.of fun a b => v (a,b)
  have hv : dotProduct (star v) v=1 := by
    simpa only [if_true] using criticalUnitary_basis_dot H i i
  have hX : X≠0 := by
    intro hX0
    have h0 : v=0 := by
      funext j
      exact congrArg (fun B : Matrix J J ℂ => B j.1 j.2) hX0
    rw [h0, dotProduct_zero] at hv
    exact zero_ne_one hv
  have he := H.mulVec_eigenvectorBasis i
  change (Eᴴ*E).mulVec v = (r : ℂ) • v at he
  rw [← Matrix.mulVec_mulVec,criticalFoldingE_conjTranspose] at he
  change (criticalFoldingE (fun a => (A a)ᴴ)).mulVec
    ((criticalFoldingE A).mulVec (fun j => X j.1 j.2)) = _ at he
  rw [criticalFoldingE_vectorize,criticalFoldingE_vectorize] at he
  have hE : F X=(r : ℂ) • X := by
    ext j k
    exact congrFun he (j,k)
  refine criticalFolding_fixed_eigenvalue_le_one d hd F ?_ ?_ ?_ X hX r hE
  · intro M hM
    change (R (K M)).PosSemidef
    have hKM : (K M).PosSemidef := criticalFoldingKraus_positive A M hM
    exact criticalFoldingKraus_positive (fun a => (A a)ᴴ) (K M) hKM
  · intro M
    change R (K Mᴴ)=(R (K M))ᴴ
    have hK (M) : (K M)ᴴ=K Mᴴ := criticalFoldingKraus_conjTranspose A M
    have hR' (M) : (R M)ᴴ=R Mᴴ := criticalFoldingKraus_conjTranspose (fun a => (A a)ᴴ) M
    rw [hR',hK]
  · exact (congrArg R hF).trans hR

end CornerActualScan
end IsingInAField
