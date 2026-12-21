import IsingInAField.CriticalGaussianResolution

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalPhase_majorana_identity_weights (L : ℕ) (anti : Bool) :
    criticalMajoranaHamiltonian ((criticalPhaseMatrix L anti).map Complex.ofRealHom) =
      ∑ j, criticalRotatedSign (criticalSignedModeBasis L anti) (criticalSignedModeBasisB L anti) j := by
  let U := criticalSignedModeBasis L anti
  let O := criticalPhaseMatrix L anti
  have hU : U.transpose*U = 1 := Matrix.mul_eq_one_comm.mp (criticalSignedModeBasis_orthogonal L anti)
  have hf : U.transpose * diagonal (fun _ : Fin L => (1 : ℝ)) * criticalSignedModeBasisB L anti = O := by
    unfold criticalSignedModeBasisB
    change U.transpose * diagonal (fun _ : Fin L => (1 : ℝ)) * (U*O) = O
    rw [show diagonal (fun _ : Fin L => (1 : ℝ)) = 1 from Matrix.diagonal_one,
      mul_one,← Matrix.mul_assoc,hU,one_mul]
  have h := criticalMajoranaHamiltonian_eq_sign_sum U (criticalSignedModeBasisB L anti) (fun _ => 1)
  rw [hf] at h
  simpa only [Complex.ofReal_one,one_smul,U,O] using h

/-- The top projector can be written in the original physical Majorana
basis using O alone. The simultaneous diagonalizing rotation of G
does not change the all-plus state. -/
theorem criticalGaussian_allPlus_eq_phaseProjector (n : ℕ) (anti : Bool) :
    let L := n+2
    let s₀ : Bits L := fun _ => false
    let O := criticalPhaseMatrix L anti
    criticalGaussianJointProjector n anti s₀ =
      criticalJointProjector 1 O (by simp)
        (Matrix.mul_eq_one_comm.mp (criticalPhaseMatrix_orthogonal L (by omega) anti)) s₀ := by
  classical
  dsimp only
  let L := n+2
  let s₀ : Bits L := fun _ => false
  let U := criticalSignedModeBasis L anti
  let V := criticalSignedModeBasisB L anti
  let O := criticalPhaseMatrix L anti
  let H := criticalMajoranaHamiltonian (O.map Complex.ofRealHom)
  let P := criticalGaussianJointProjector n anti
  let E := P s₀
  let D : Matrix (Bits L) (Bits L) ℂ := criticalJointProjector 1 O (by simp)
    (Matrix.mul_eq_one_comm.mp (criticalPhaseMatrix_orthogonal L (by omega) anti)) s₀
  have hU : U*U.transpose = 1 := criticalSignedModeBasis_orthogonal L anti
  have hV : V*V.transpose = 1 := criticalSignedModeBasisB_orthogonal L (by omega) anti
  have hO : O*O.transpose = 1 := Matrix.mul_eq_one_comm.mp (criticalPhaseMatrix_orthogonal L (by omega) anti)
  have hP (s : Bits L) (j : Fin L) :
      criticalRotatedSign U V j * P s = (chainSpin (s j) : ℂ) • P s :=
    criticalJointProjector_sign_action U V hU hV s j
  have hP' (s : Bits L) (j : Fin L) :
      P s * criticalRotatedSign U V j = (chainSpin (s j) : ℂ) • P s := by
    have hs := congrArg Matrix.conjTranspose (hP s j)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,
      show (P s).conjTranspose = P s from criticalGaussianJointProjector_isHermitian n anti s,
      criticalRotatedSign_isHermitian (n+1) U V hU hV,Complex.star_def,Complex.conj_ofReal] at hs
    exact hs
  have hDH : H * D = (L : ℂ) • D := by
    have hId := criticalMajoranaHamiltonian_eq_sign_sum (1 : Matrix (Fin L) (Fin L) ℝ) O
      (fun _ => 1)
    have hId' : H = ∑ j, criticalRotatedSign 1 O j := by
      simpa [H,Matrix.diagonal_one] using hId
    have hd (j : Fin L) : criticalRotatedSign 1 O j * D = D := by
      have := criticalJointProjector_sign_action (1 : Matrix (Fin L) (Fin L) ℝ) O
        (by simp) hO s₀ j
      simpa [D,s₀,chainSpin] using this
    rw [hId',Matrix.sum_mul]
    rw [Finset.sum_congr rfl (fun j _ => hd j),Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℂ L D).symm
  have hPH (s : Bits L) : P s * H = ((∑ j, chainSpin (s j) : ℝ) : ℂ) • P s := by
    rw [show H = ∑ j, criticalRotatedSign U V j from criticalPhase_majorana_identity_weights L anti,
      Matrix.mul_sum]
    simp_rw [hP',Complex.ofReal_sum,Finset.sum_smul]
  have hOrth (s : Bits L) (hs : s ≠ s₀) : P s * D = 0 := by
    obtain ⟨j,hj⟩ : ∃ j, s j = true := by
      by_contra! he
      apply hs
      funext j
      cases ht : s j <;> simp_all [s₀]
    have hl : (∑ j, chainSpin (s j)) < (L : ℝ) := by
      have h : (∑ j : Fin L, chainSpin (s j)) < ∑ _j : Fin L, (1 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro i _
          cases hi : s i <;> simp [chainSpin,hi]
        · exact ⟨j,Finset.mem_univ j, by simp [chainSpin,hj]⟩
      simpa using h
    have he : ((∑ j, chainSpin (s j) : ℝ) : ℂ) • (P s * D) = (L : ℂ) • (P s * D) := by
      rw [← Matrix.smul_mul,← hPH,Matrix.mul_assoc,hDH,Matrix.mul_smul]
    have hne : ((∑ j, chainSpin (s j) : ℝ) : ℂ) - (L : ℂ) ≠ 0 := by
      exact sub_ne_zero.mpr (fun h => hl.ne (Complex.ofReal_injective h))
    apply (smul_eq_zero.mp ?_).resolve_left hne
    rw [sub_smul,he,sub_self]
  have hED : E*D = D := by
    have h := criticalGaussianJointProjector_sum n anti
    change (∑ s, P s) = 1 at h
    have he : (∑ s, P s) * D = D := by rw [h,one_mul]
    rw [Matrix.sum_mul,Finset.sum_eq_single s₀] at he
    · exact he
    · intro s _ hs
      exact hOrth s hs
    · simp
  have hEH : E.conjTranspose = E := criticalGaussianJointProjector_isHermitian n anti s₀
  have hDHer : D.conjTranspose = D :=
    criticalJointPartial_isHermitian (n+1) _ _ _ _ _ _
  have hDE : D*E = D := by
    have h := congrArg Matrix.conjTranspose hED
    simpa only [Matrix.conjTranspose_mul,hEH,hDHer] using h
  have hEid : E*E = E := criticalGaussianJointProjector_idempotent n anti s₀
  have hDid : D*D = D := criticalJointPartial_idempotent _ _ _ _ _ _
  have hW : (E-D).IsHermitian := by change (E-D).conjTranspose = _; rw [Matrix.conjTranspose_sub,hEH,hDHer]
  have hWid : (E-D)*(E-D) = E-D := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,hEid,hDid,hED,hDE,sub_self,sub_zero]
  have hWt : trace (E-D) = 0 := by
    rw [Matrix.trace_sub,criticalGaussianJointProjector_trace n anti s₀,
      show trace D = 1 from criticalJointProjector_trace _ _ _ _ _,sub_self]
  exact sub_eq_zero.mp (critical_hermitian_idempotent_eq_zero_of_trace _ hW hWid hWt)

end CornerActualScan
end IsingInAField
