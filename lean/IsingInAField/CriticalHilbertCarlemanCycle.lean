import IsingInAField.CriticalHilbertExpBox

open MeasureTheory Set
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalHilbertCarlemanKernel (x y : ℝ) : ℝ := 1/(Real.pi*(x+y))

noncomputable def criticalHilbertCarlemanCycle {m : ℕ} (x : Fin (m+1) → ℝ) : ℝ :=
  (∏ i : Fin m, criticalHilbertCarlemanKernel (x i.castSucc) (x i.succ)) *
    criticalHilbertCarlemanKernel (x (Fin.last m)) (x 0)

private theorem criticalHilbertCarleman_exp_pair {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    Real.exp (u/2) * criticalHilbertCarlemanKernel (a*Real.exp u) (a*Real.exp v) *
      (a*Real.exp (v/2)) = criticalHilbertConvolutionKernel (v-u) := by
  rw [show v-u=-(u-v) by ring,criticalHilbertConvolutionKernel,neg_div,Real.cosh_neg]
  rw [← criticalHilbertKernel_exp_coordinates]
  unfold criticalHilbertCarlemanKernel
  have hp := Real.pi_ne_zero
  have hsum := (add_pos (Real.exp_pos u) (Real.exp_pos v)).ne'
  have hsum' : a*Real.exp u+a*Real.exp v ≠ 0 := by positivity
  field_simp [ha.ne',hp,hsum,hsum']
  ring

theorem criticalHilbertCarlemanCycle_exp {m : ℕ} {a : ℝ} (ha : 0 < a) (z : Fin (m+1) → ℝ) :
    (∏ i, criticalHilbertExpBox a z i) * criticalHilbertCarlemanCycle (criticalHilbertExpBox a z) =
      criticalHilbertFiniteCycle z := by
  let p (i : Fin (m+1)) := Real.exp (z i/2)
  let q (i : Fin (m+1)) := a*p i
  let x := criticalHilbertExpBox a z
  have hJac : (∏ i, x i) = (∏ i, p i)*(∏ i, q i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change a*Real.exp (z i) = Real.exp (z i/2)*(a*Real.exp (z i/2))
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  have hsucc (i : Fin m) :
      criticalHilbertConvolutionKernel (z i.succ-z i.castSucc) =
        p i.castSucc * criticalHilbertCarlemanKernel (x i.castSucc) (x i.succ) * q i.succ :=
    (criticalHilbertCarleman_exp_pair ha _ _).symm
  have hlast :
      criticalHilbertConvolutionKernel (z 0-z (Fin.last m)) =
        p (Fin.last m) * criticalHilbertCarlemanKernel (x (Fin.last m)) (x 0) * q 0 :=
    (criticalHilbertCarleman_exp_pair ha _ _).symm
  unfold criticalHilbertFiniteCycle criticalHilbertCarlemanCycle
  simp_rw [hsucc, hlast, Finset.prod_mul_distrib]
  rw [hJac,Fin.prod_univ_castSucc p,Fin.prod_univ_succ q]
  ring

theorem criticalHilbertCarlemanCycle_integral {a : ℝ} (ha : 0 < a) (m : ℕ) (T : ℝ) :
    (∫ x : Fin (m+1) → ℝ in Set.univ.pi (fun _ => Icc a (a*Real.exp T)),
      criticalHilbertCarlemanCycle x) = criticalHilbertWindowMoment m T := by
  rw [criticalHilbertExpBox_integral ha]
  exact setIntegral_congr_fun ((isCompact_univ_pi fun _ => isCompact_Icc).isClosed.measurableSet)
    (fun z _ => criticalHilbertCarlemanCycle_exp ha z)

end CornerActualScan
end IsingInAField
