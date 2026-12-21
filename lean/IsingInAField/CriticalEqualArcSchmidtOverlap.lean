import IsingInAField.CriticalMPSEqualArcFermionic
import IsingInAField.CriticalSchmidtMatrixOverlap
import IsingInAField.CriticalPhysicalCutRenyi

open Matrix
open scoped Topology ComplexOrder BigOperators
namespace IsingInAField
namespace CornerActualScan

private theorem criticalCutOverlap_eq {m n : ℕ} (v w : Bits (m+n) → ℂ) :
    criticalMatrixOverlap (criticalCutCoefficients m n v) (criticalCutCoefficients m n w) =
      dotProduct (star v) w := by
  unfold criticalMatrixOverlap dotProduct
  change (∑ x : Bits m, ∑ y : Bits n, star (v (Fin.append x y)) * w (Fin.append x y)) = _
  rw [← Fintype.sum_prod_type']
  exact (Fin.appendEquiv m n).sum_comp (fun a => star (v a) * w a)

private theorem criticalCutGram_rpow_pos {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] (V : Matrix X Y ℂ)
    (hn : (criticalMatrixOverlap V V).re = 1) {α : ℝ} (hα : 0<α) :
    0 < ∑ j, ((Matrix.posSemidef_self_mul_conjTranspose V).isHermitian.eigenvalues j)^α := by
  classical
  let h := Matrix.posSemidef_self_mul_conjTranspose V
  let p := h.isHermitian.eigenvalues
  have hp (j) : 0 ≤ p j := h.eigenvalues_nonneg j
  have hz : ∃ j, 0 < p j := by
    by_contra! H
    have h0 (j) : p j = 0 := le_antisymm (H j) (hp j)
    have hs := h.isHermitian.spectral_theorem
    change V*Vᴴ = _ at hs
    have he : (fun j => (p j : ℂ)) = (fun _ => 0) := by ext j; simp [h0]
    change V*Vᴴ = _ * Matrix.diagonal (fun j => (p j : ℂ)) * _ at hs
    rw [he,Matrix.diagonal_zero,mul_zero,zero_mul] at hs
    have hh : Matrix.trace (V*Vᴴ) = criticalMatrixOverlap V V := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        criticalMatrixOverlap]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs,Matrix.trace_zero] at hh
    rw [← hh,Complex.zero_re] at hn
    norm_num at hn
  obtain ⟨j,hj⟩ := hz
  exact (Real.rpow_pos_of_pos hj α).trans_le
    (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp i) α) (Finset.mem_univ j))

/-- E23 upper bound with the exact bond/parity count, for a unit target
and a rotated trace-product trial satisfying its squared norm bound. -/
theorem criticalEqualArc_schmidt_overlap_le {m n D : ℕ} (hm : 0<m) (hD : 0<D)
    (U : Fin (m*n+m*n) → Bool → Matrix (Fin D) (Fin D) ℂ)
    (w : Bits (m*n+m*n) → ℂ) (hw : dotProduct (star w) w = 1)
    (hU : (dotProduct (star (criticalSiteProductTrial U)) (criticalSiteProductTrial U)).re ≤ (D : ℝ)^2)
    {α : ℝ} (hα : 1<α) :
    let σ := (criticalEqualArcOldOrder m n).symm
    Complex.normSq (dotProduct (star w) (criticalSiteProductTrial U)) ≤
      (D : ℝ)^2 * Real.exp (((α-1)/α) *
        (2*(m : ℝ)*Real.log (D : ℝ) + (m : ℝ)*Real.log 2 - criticalPhysicalCutRenyi σ w α)) := by
  classical
  let σ := (criticalEqualArcOldOrder m n).symm
  let R := criticalFermionicReorder σ
  let v := criticalSiteProductTrial U
  let W := criticalCutCoefficients (m*n) (m*n) (R.mulVec w)
  let V := criticalCutCoefficients (m*n) (m*n) (R.mulVec v)
  let r : ℕ := 2^m * D^(m+m)
  have hR : Rᴴ*R=1 := criticalFermionicReorder_unitary σ
  have hw' : criticalMatrixOverlap W W = 1 :=
    (criticalCutOverlap_eq _ _).trans ((criticalUnitary_dot_preserve R hR w w).trans hw)
  have hZ := criticalCutGram_rpow_pos W (by rw [hw',Complex.one_re]) (by linarith : 0 < α)
  have hov : criticalMatrixOverlap W V = dotProduct (star w) v :=
    (criticalCutOverlap_eq _ _).trans (criticalUnitary_dot_preserve R hR w v)
  have hnorm : (∑ i, ∑ j, Complex.normSq (V i j)) ≤ (D : ℝ)^2 := by
    rw [← criticalMatrixOverlap_self_re]
    rw [(criticalCutOverlap_eq _ _).trans (criticalUnitary_dot_preserve R hR v v)]
    exact hU
  have hh := criticalSchmidt_matrix_overlap_le W V r (by dsimp [r]; positivity)
    (criticalSiteProductTrial_equalArc_fermionic_rank hm U) hα hZ
  rw [hov] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right hnorm (Real.exp_nonneg _)).trans_eq ?_)
  congr 2
  have hlog : Real.log (r : ℝ) = 2*(m : ℝ)*Real.log (D : ℝ) + (m : ℝ)*Real.log 2 := by
    simp only [r,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    ring
  rw [hlog]
  unfold criticalPhysicalCutRenyi
  change _ = _
  congr 1
  ring

end CornerActualScan
end IsingInAField
