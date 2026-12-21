import IsingInAField.CriticalFoldingTopSelection
import IsingInAField.CriticalFoldingSchmidtTail
import IsingInAField.CriticalFoldingEndGram

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- An explicit rank-D approximation obtained by cutting rows in the
orthonormal eigenbasis of the actual left reduced density matrix. -/
theorem criticalFolding_spectral_truncation {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix X Y ℂ) (S : Finset X) :
    let H := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian
    ∃ T : Matrix X Y ℂ, T.rank ≤ S.card ∧
      (∑ i, ∑ j, Complex.normSq ((M-T) i j)) = ∑ i ∈ Sᶜ, H.eigenvalues i := by
  classical
  dsimp only
  let H := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian
  let p := H.eigenvalues
  let W : Matrix X X ℂ := H.eigenvectorUnitary
  let B := Wᴴ*M
  have hW : Wᴴ*W=1 := by
    simpa only [W,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self H.eigenvectorUnitary
  have hW' : W*Wᴴ=1 := Matrix.mul_eq_one_comm.mp hW
  have hB : B*Bᴴ=diagonal (fun i => (p i : ℂ)) := by
    simpa only [B,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      using H.star_mul_self_mul_eq_diagonal
  let T := W.submatrix id (Subtype.val : {i // i∈S} → X) *
    B.submatrix (Subtype.val : {i // i∈S} → X) id
  let R : Matrix X Y ℂ := Matrix.of fun i j => if i∈S then 0 else B i j
  refine ⟨T,(Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe _)),?_⟩
  have hS : Sᶜ = Finset.univ.filter (fun i => i∉S) := by
    ext i
    simp
  have hTR : M-T=W*R := by
    have hWB : W*B=M := by rw [show B=Wᴴ*M from rfl,← Matrix.mul_assoc,hW',Matrix.one_mul]
    have hsplit : W*B=T+W*R := by
      ext i j
      simp only [T,R,Matrix.add_apply,Matrix.mul_apply,Matrix.submatrix_apply,
        Matrix.of_apply,id_eq]
      change (∑ k, W i k*B k j) =
        (∑ k ∈ S.attach, W i k.val*B k.val j)+∑ k, W i k*(if k∈S then 0 else B k j)
      rw [Finset.sum_attach S (fun k => W i k * B k j)]
      simp only [mul_ite,mul_zero]
      symm
      simpa only [hS,Finset.sum_filter,ite_not] using
        Finset.sum_add_sum_compl S (fun k => W i k * B k j)
    exact sub_eq_iff_eq_add.mpr (hWB.symm.trans (hsplit.trans (add_comm _ _)))
  have hmass : (∑ i,∑ j,Complex.normSq ((W*R) i j)) =
      ∑ i,∑ j,Complex.normSq (R i j) := by
    rw [criticalFolding_frobeniusSq_trace,criticalFolding_frobeniusSq_trace]
    congr 1
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc R Rᴴ Wᴴ,
      Matrix.trace_mul_cycle' W (R*Rᴴ) Wᴴ,← Matrix.mul_assoc,hW,Matrix.one_mul]
  rw [hTR,hmass]
  have hrow (i : X) : (∑ j,Complex.normSq (B i j))=p i := by
    have he := congrArg (fun A : Matrix X X ℂ => (A i i).re) hB
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
      Complex.normSq_apply,Complex.mul_re,Complex.star_def] using he
  calc
    _ = ∑ i, if i∈S then 0 else p i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈S <;> simp [R,hi,hrow]
    _ = ∑ i ∈ Sᶜ, p i := by
      rw [hS,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈S <;> simp [hi]

end CornerActualScan
end IsingInAField
