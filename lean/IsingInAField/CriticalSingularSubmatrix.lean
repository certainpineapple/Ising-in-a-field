import IsingInAField.CriticalSingularCountComparison

open Matrix
open scoped InnerProductSpace

namespace IsingInAField
namespace CornerActualScan

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ']

private def criticalSelectMatrix (f : ι' ↪ ι) [DecidableEq ι] : Matrix ι' ι ℝ :=
  Matrix.of fun i j => if f i = j then 1 else 0

private theorem criticalSelectMatrix_toEuclidean (f : ι' ↪ ι) [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (i : ι') :
    Matrix.toEuclideanLin (criticalSelectMatrix f) x i = x (f i) := by
  rw [Matrix.toEuclideanLin_apply]
  simp [criticalSelectMatrix,Matrix.mulVec, dotProduct,ite_mul]

private theorem critical_euclideanLin_mul {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (x : EuclideanSpace ℝ γ) :
    Matrix.toEuclideanLin (A*B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  apply (WithLp.equiv 2 (α → ℝ)).injective
  rw [Matrix.piLp_equiv_toEuclideanLin_apply,Matrix.piLp_equiv_toEuclideanLin_apply,
    Matrix.piLp_equiv_toEuclideanLin_apply,Matrix.mulVec_mulVec]

private theorem criticalSelectMatrix_transpose_isometry (f : κ' ↪ κ)
    (x : EuclideanSpace ℝ κ') :
    ‖Matrix.toEuclideanLin (criticalSelectMatrix f).transpose x‖ = ‖x‖ := by
  have hS : criticalSelectMatrix f*(criticalSelectMatrix f).transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases h : i=j
    · subst j
      simp [criticalSelectMatrix,Matrix.one_apply,ite_mul]
    · have hh : f i ≠ f j := fun he => h (f.injective he)
      simp [criticalSelectMatrix,Matrix.one_apply,h,hh,ite_mul]
  have hEq : (Matrix.toEuclideanLin (criticalSelectMatrix f)).comp
      (Matrix.toEuclideanLin (criticalSelectMatrix f).transpose) = LinearMap.id := by
    ext x j
    have := congrArg (fun A : Matrix κ' κ' ℝ => Matrix.toEuclideanLin A x j) hS
    simpa [critical_euclideanLin_mul,Matrix.toEuclideanLin_apply,LinearMap.comp_apply] using this
  have hin (x : EuclideanSpace ℝ κ') :
      ⟪Matrix.toEuclideanLin (criticalSelectMatrix f).transpose x,
          Matrix.toEuclideanLin (criticalSelectMatrix f).transpose x⟫_ℝ =
        ⟪x, x⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
    change ⟪x, (Matrix.toEuclideanLin (criticalSelectMatrix f)).comp
      (Matrix.toEuclideanLin (criticalSelectMatrix f)).adjoint x⟫_ℝ = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
      hEq,LinearMap.id_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa only [real_inner_self_eq_norm_sq] using hin x)

/-- A rectangular submatrix obtained by injective row and column
selection has no more high singular modes than the parent matrix. -/
theorem criticalSingularHigh_submatrix (A : Matrix ι κ ℝ) (f : ι' ↪ ι) (g : κ' ↪ κ)
    {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (A.submatrix f g) t).card ≤ (criticalSingularHigh A t).card := by
  classical
  let B := A.submatrix f g
  let Q := Matrix.toEuclideanLin (criticalSelectMatrix g).transpose
  let U := criticalSingularHigh B t
  let W := criticalSingularHigh A t
  let P := criticalSingularExpand B t
  let L : (U → ℝ) →ₗ[ℝ] (W → ℝ) := (criticalSingularRestrict A t).comp (Q.comp P)
  have hmul : B = criticalSelectMatrix f * A * (criticalSelectMatrix g).transpose := by
    ext i j
    simp [B,criticalSelectMatrix,Matrix.mul_apply,ite_mul,mul_ite]
  have hnorm (x : EuclideanSpace ℝ κ') : ‖Matrix.toEuclideanLin B x‖ ≤ ‖Matrix.toEuclideanLin A (Q x)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hmul,critical_euclideanLin_mul,critical_euclideanLin_mul,
      PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp only [criticalSelectMatrix_toEuclidean]
    let w (i : ι) := ‖Matrix.toEuclideanLin A (Q x) i‖^2
    change (∑ i : ι', w (f i)) ≤ ∑ i : ι, w i
    calc
      _ = ∑ i ∈ Finset.univ.image f, w i := (Finset.sum_image f.injective.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have hker (x : U → ℝ) (hx : L x = 0) : x = 0 := by
    by_cases hn : x = 0
    · exact hn
    exfalso
    have hA : criticalSingularRestrict A t (Q (P x)) = 0 := hx
    have hle := criticalSingular_le_of_restrict_zero A ht (Q (P x)) hA
    change ‖Matrix.toEuclideanLin A (Q (P x))‖ ≤ t*‖Q (P x)‖ at hle
    rw [show ‖Q (P x)‖ = ‖P x‖ from criticalSelectMatrix_transpose_isometry g (P x)] at hle
    have hlt := criticalSingular_expand_lt B ht (x := x) hn
    exact (not_lt_of_ge ((hnorm (P x)).trans hle)) hlt
  have hlin : Function.Injective L := by
    intro x y h
    apply sub_eq_zero.mp
    exact hker _ (by rw [map_sub,h,sub_self])
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective hlin)

end CornerActualScan
end IsingInAField
