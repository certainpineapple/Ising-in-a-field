import IsingInAField.CriticalFoldingPositiveSpectrum

open Matrix
open scoped BigOperators ComplexOrder Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_diagonal_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    (p : I→ℝ) (hp : ∀ i, 0≤p i ∧ p i≤1) :
    ‖diagonal (fun i => (p i : ℂ))‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul]
  let y := (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) (diagonal fun i => (p i : ℂ))) x
  have hy (i : I) : y i = (p i : ℂ)*x i := by
    change ((Matrix.toEuclideanLin (diagonal fun i => (p i : ℂ))) x) i = _
    rw [Matrix.toEuclideanLin_apply]
    exact Matrix.mulVec_diagonal _ _ _
  change ‖y‖ ≤ ‖x‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i).1]
  exact pow_le_pow_left₀ (mul_nonneg (hp i).1 (norm_nonneg _)) (by
    simpa using mul_le_mul_of_nonneg_right (hp i).2 (norm_nonneg (x i))) 2

/-- Balanced Gram identities imply that the local E transfer is a contraction
and has Euclidean operator norm exactly one, also for unequal bond dimensions. -/
theorem criticalFolding_balanced_E_norm {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty J]
    (A : Bool → Matrix I J ℂ) (d : J → ℝ) (e : I → ℝ) (hd : ∀ i, 0<d i)
    (hF : criticalFoldingKraus A (diagonal fun i => (d i : ℂ)) = diagonal fun i => (e i : ℂ))
    (hR : criticalFoldingKraus (fun a => (A a)ᴴ) (diagonal fun i => (e i : ℂ)) =
      diagonal fun i => (d i : ℂ)) :
    ‖criticalFoldingE A‖=1 := by
  classical
  let E := criticalFoldingE A
  let H := Matrix.posSemidef_conjTranspose_mul_self E
  let U := H.isHermitian.eigenvectorUnitary
  let p := H.isHermitian.eigenvalues
  let D := diagonal (fun i => (p i : ℂ))
  have hD : Eᴴ*E=(U : Matrix (J×J) (J×J) ℂ)*D*(U : Matrix (J×J) (J×J) ℂ)ᴴ :=
    H.isHermitian.spectral_theorem
  have hD' : Dᴴ=D := by
    unfold D
    rw [Matrix.diagonal_conjTranspose]
    simp [Complex.star_def]
  have hn : ‖Eᴴ*E‖=‖D‖ := by
    rw [hD,mul_assoc,CStarRing.norm_coe_unitary_mul,← Matrix.l2_opNorm_conjTranspose
      (D*(U : Matrix (J×J) (J×J) ℂ)ᴴ),Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hD',CStarRing.norm_coe_unitary_mul]
  have hupper : ‖Eᴴ*E‖≤1 := hn.trans_le (criticalFolding_diagonal_norm_le p
    (fun i => ⟨H.eigenvalues_nonneg i, criticalFolding_balanced_gram_eigenvalues_le A d e hd hF hR i⟩))
  let S := diagonal (fun i => (d i : ℂ))
  let s : J×J → ℂ := fun j => S j.1 j.2
  have hs : (Eᴴ*E).mulVec s=s := by
    rw [← Matrix.mulVec_mulVec,criticalFoldingE_conjTranspose]
    change (criticalFoldingE (fun a => (A a)ᴴ)).mulVec
      ((criticalFoldingE A).mulVec (fun j => S j.1 j.2)) = _
    rw [criticalFoldingE_vectorize]
    change (criticalFoldingE (fun a => (A a)ᴴ)).mulVec
      (fun j => criticalFoldingKraus A (diagonal fun i => (d i : ℂ)) j.1 j.2) = _
    rw [hF,criticalFoldingE_vectorize,hR]
  let s' := (EuclideanSpace.equiv (J×J) ℂ).symm s
  have hs' : 0<‖s'‖ := by
    apply norm_pos_iff.mpr
    intro h0
    let j : J := Classical.choice inferInstance
    have hz : (d j : ℂ)=0 := by
      have hh := congrArg (fun t => (EuclideanSpace.equiv (J×J) ℂ) t (j,j)) h0
      simpa [s',s,S] using hh
    exact (hd j).ne' (Complex.ofReal_eq_zero.mp hz)
  have hnorm := Matrix.l2_opNorm_mulVec (Eᴴ*E) s'
  change ‖(EuclideanSpace.equiv (J×J) ℂ).symm ((Eᴴ*E).mulVec s)‖ ≤ ‖Eᴴ*E‖*‖s'‖ at hnorm
  rw [hs] at hnorm
  have hlower : 1≤‖Eᴴ*E‖ := (le_mul_iff_one_le_left hs').mp hnorm
  have h1 := le_antisymm hupper hlower
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  change ‖E‖=1
  nlinarith [norm_nonneg E, sq_nonneg (‖E‖-1)]

end CornerActualScan
end IsingInAField
