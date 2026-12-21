import IsingInAField.CriticalSchmidtProjectionWeights
import IsingInAField.CriticalPhysicalTopIndex

open Matrix
open scoped BigOperators ComplexOrder

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalMatrixOverlap {X Y : Type*} [Fintype X] [Fintype Y]
    (S T : Matrix X Y ℂ) : ℂ := ∑ x, ∑ y, star (S x y) * T x y

private theorem criticalMatrixOverlap_unitary {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (W : Matrix X X ℂ) (hW : Wᴴ*W=1) (S T : Matrix X Y ℂ) :
    criticalMatrixOverlap (W*S) (W*T) = criticalMatrixOverlap S T := by
  unfold criticalMatrixOverlap
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=X)) (t:=Finset.univ (α:=Y))]
  apply Finset.sum_congr rfl
  intro y _
  exact criticalUnitary_dot_preserve W hW (fun x => S x y) (fun x => T x y)

theorem criticalMatrixOverlap_self_re {X Y : Type*} [Fintype X] [Fintype Y]
    (S : Matrix X Y ℂ) :
    (criticalMatrixOverlap S S).re = ∑ x, ∑ y, Complex.normSq (S x y) := by
  simp only [criticalMatrixOverlap,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [Complex.normSq_apply,Complex.star_def,Complex.mul_re]

/-- Rectangular coefficient matrices: the exact squared overlap is bounded
by the squared norm of the trial times the target Rényi rank factor. -/
theorem criticalSchmidt_matrix_overlap_le {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (S T : Matrix X Y ℂ) (r : ℕ) (hr : 0<r) (hT : T.rank≤r) {α : ℝ} (hα : 1<α)
    (hZ : 0 < ∑ j, ((Matrix.posSemidef_self_mul_conjTranspose S).isHermitian.eigenvalues j)^α) :
    Complex.normSq (criticalMatrixOverlap S T) ≤
      (∑ x, ∑ y, Complex.normSq (T x y)) *
        Real.exp (((α-1)/α) * (Real.log (r : ℝ) -
          Real.log (∑ j, ((Matrix.posSemidef_self_mul_conjTranspose S).isHermitian.eigenvalues j)^α)/(1-α))) := by
  classical
  let hTg := (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian
  let A : Matrix X X ℂ := hTg.eigenvectorUnitary
  let t := hTg.eigenvalues
  let s := Finset.univ.filter (fun j => (t j : ℂ) ≠ 0)
  let S' := Aᴴ*S
  let T' := Aᴴ*T
  have hA : Aᴴ*A=1 := by
    simpa only [A,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hTg.eigenvectorUnitary
  have hA' : A*Aᴴ=1 := by
    simpa only [A,Matrix.star_eq_conjTranspose] using unitary.coe_mul_star_self hTg.eigenvectorUnitary
  have hD (M : Matrix X Y ℂ) : (Aᴴ*M)*(Aᴴ*M)ᴴ = Aᴴ*(M*Mᴴ)*A := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hT' : T'*T'ᴴ = Matrix.diagonal (fun j => (t j : ℂ)) := by
    rw [hD]
    simpa only [A,t,Matrix.star_eq_conjTranspose] using hTg.star_mul_self_mul_eq_diagonal
  have hsupport (i : X) (hi : i ∉ s) (j : Y) : T' i j = 0 := by
    have ht : (t i : ℂ) = 0 := by simpa [s] using hi
    have hh := congrArg (fun A : Matrix X X ℂ => (A i i).re) hT'
    have hmass : (∑ k, Complex.normSq (T' i k)) = 0 := by
      simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,ht,
        Complex.re_sum,Complex.normSq_apply,Complex.mul_re,Complex.star_def] using hh
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Complex.normSq_nonneg (T' i k))).mp hmass j (Finset.mem_univ _))
  have hcard : s.card ≤ r := by
    have hh : s.card = (Matrix.diagonal (fun j => (t j : ℂ))).rank := by
      rw [Matrix.rank_diagonal]
      exact (Fintype.card_subtype (fun j => (t j : ℂ) ≠ 0)).symm
    rw [hh,← hT',Matrix.rank_self_mul_conjTranspose]
    exact (Matrix.rank_mul_le_right _ _).trans hT
  let hSg := Matrix.posSemidef_self_mul_conjTranspose S
  let p := hSg.isHermitian.eigenvalues
  let B : Matrix X X ℂ := hSg.isHermitian.eigenvectorUnitary
  let W := Aᴴ*B
  have hB : B ∈ Matrix.unitaryGroup X ℂ := hSg.isHermitian.eigenvectorUnitary.prop
  have hW : W ∈ Matrix.unitaryGroup X ℂ := by
    apply (Matrix.mem_unitaryGroup_iff).mpr
    have hBB : B*Bᴴ=1 := by
      simpa only [Matrix.star_eq_conjTranspose] using unitary.mul_star_self_of_mem hB
    change (Aᴴ*B)*(Aᴴ*B)ᴴ = 1
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      mul_assoc,← mul_assoc B, hBB, one_mul, hA]
  have hS' : S'*S'ᴴ = W * Matrix.diagonal (fun j => (p j : ℂ)) * Wᴴ := by
    rw [hD]
    have hS := hSg.isHermitian.spectral_theorem
    change S*Sᴴ = B*Matrix.diagonal (fun j => (p j : ℂ))*Bᴴ at hS
    rw [hS]
    simp only [W,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  obtain ⟨hc0,hc1,hcs⟩ := criticalSchmidt_unitary_weights W hW s
  have hpr := criticalSchmidt_projected_mass S' W p s hS'
  have hp (i : X) : 0 ≤ p i := hSg.eigenvalues_nonneg i
  have hh := criticalSchmidt_weighted_le_renyi p (fun j => ∑ i ∈ s, Complex.normSq (W i j))
    hp hc0 hc1 r hr (hcs.trans_le (Nat.cast_le.mpr hcard)) hα hZ
  have hov : criticalMatrixOverlap S' T' = criticalMatrixOverlap S T := by
    exact criticalMatrixOverlap_unitary _ (by simpa only [Matrix.conjTranspose_conjTranspose] using hA') S T
  have hn : (∑ x, ∑ y, Complex.normSq (T' x y)) = ∑ x, ∑ y, Complex.normSq (T x y) := by
    rw [← criticalMatrixOverlap_self_re, ← criticalMatrixOverlap_self_re,
      criticalMatrixOverlap_unitary _ (by simpa only [Matrix.conjTranspose_conjTranspose] using hA') T T]
  have hbound := criticalSchmidt_overlap_of_support (fun x y => S' x y) (fun x y => T' x y) s hsupport
  change Complex.normSq (criticalMatrixOverlap S' T') ≤ _ at hbound
  rw [hov,hn,hpr] at hbound
  refine hbound.trans ?_
  rw [mul_comm (∑ j, (∑ i ∈ s, Complex.normSq (W i j)) * p j)]
  exact mul_le_mul_of_nonneg_left hh
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg (T x y))

end CornerActualScan
end IsingInAField
