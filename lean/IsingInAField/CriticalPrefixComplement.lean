import IsingInAField.CriticalPhaseKernel
import IsingInAField.CriticalPhysicalCanonicalModes
import IsingInAField.CriticalModeRenyiDifference

open Matrix Set Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- The phase kernel depends on the signed difference of the sites. -/
theorem criticalPhaseMatrix_eq_of_difference {L L' : ℕ} (hL : L=L') (anti : Bool)
    {i j : Fin L} {i' j' : Fin L'}
    (h : (i.val : ℤ)-j.val = (i'.val : ℤ)-j'.val) :
    criticalPhaseMatrix L anti i j = criticalPhaseMatrix L' anti i' j' := by
  subst L'
  apply Complex.ofReal_injective
  rw [criticalPhaseMatrix_entry,criticalPhaseMatrix_entry]
  have hh : (i.val : ℝ)-j.val = (i'.val : ℝ)-j'.val := by exact_mod_cast h
  rw [hh]

/-- Interchanging the lengths of the two arcs gives the transposed
cross block, reversing both within-arc coordinate orders. -/
theorem criticalPrefixCross_swap (m n : ℕ) :
    criticalReorderedPhaseCross (Equiv.refl (Fin (n+m))) =
      Matrix.reindex Fin.revPerm Fin.revPerm
        (criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))).transpose := by
  ext i j
  change criticalPhaseMatrix (n+m) true (Fin.castAdd m i) (Fin.natAdd n j) =
    criticalPhaseMatrix (m+n) true (Fin.castAdd n j.rev) (Fin.natAdd m i.rev)
  apply criticalPhaseMatrix_eq_of_difference (Nat.add_comm n m)
  have hi : ((i.rev.val : ℤ)+i.val+1) = n := by
    exact_mod_cast (show i.rev.val+i.val+1=n by rw [Fin.val_rev]; have := i.isLt; omega)
  have hj : ((j.rev.val : ℤ)+j.val+1) = m := by
    exact_mod_cast (show j.rev.val+j.val+1=m by rw [Fin.val_rev]; have := j.isLt; omega)
  change (i.val : ℤ)-(n+j.val : ℕ) = (j.rev.val : ℤ)-(m+i.rev.val : ℕ)
  push_cast
  omega

/-- Prefix and complement have the same Rényi mode sum. The exchange
can be applied even when one of the two mode families includes more
zero singular values than the other. -/
theorem criticalPrefixCanonical_renyi_swap {α : ℝ} (hα : 0 < α) {m n : ℕ} (hL : 0 < m+n) :
    (∑ i, criticalCrossRenyi α (criticalPhysicalCrossModes (Equiv.refl (Fin (m+n))) i)) =
      ∑ i, criticalCrossRenyi α (criticalPhysicalCrossModes (Equiv.refl (Fin (n+m))) i) := by
  let s := criticalPhysicalCrossModes (Equiv.refl (Fin (m+n)))
  let v := criticalPhysicalCrossModes (Equiv.refl (Fin (n+m)))
  have hs (i : Fin m) : s i ∈ Icc (0 : ℝ) 1 := criticalPhysicalCrossModes_mem hL _ i
  have hv (i : Fin n) : v i ∈ Icc (0 : ℝ) 1 := criticalPhysicalCrossModes_mem (by omega) _ i
  have he (t : ℝ) (ht : 0 ≤ t) : criticalModeCount s t = criticalModeCount v t := by
    unfold criticalModeCount s v
    rw [criticalPhysicalCrossModes_count _ ht,criticalPhysicalCrossModes_count _ ht,
      criticalPrefixCross_swap,criticalSingularHigh_reindex _ _ _ ht,criticalSingularHigh_transpose _ ht]
  have ha : 0 ≤ min α 1/2 := by have := lt_min hα zero_lt_one; positivity
  have hlim := critical_mode_renyi_difference hα (fun _ : ℕ => s) (fun _ : ℕ => v)
    (fun _ => hs) (fun _ => hv) (fun _ => 1) (by simp) (fun t ht => by
      change Tendsto (fun _ : ℕ => (criticalModeCount s t-criticalModeCount v t)/1) atTop (𝓝 0)
      rw [he t ht.1.le,sub_self,zero_div]
      exact tendsto_const_nhds)
    ⟨(m : ℝ)+n,by positivity, Filter.Eventually.of_forall (fun _ t ht => by
      rw [div_one,div_one]
      have hm : criticalModeCount s t ≤ m := by
        unfold criticalModeCount
        exact_mod_cast (by simpa using Finset.card_filter_le Finset.univ (fun i => t < s i) :
          (Finset.univ.filter (fun i => t < s i)).card ≤ m)
      have hn : criticalModeCount v t ≤ n := by
        unfold criticalModeCount
        exact_mod_cast (by simpa using Finset.card_filter_le Finset.univ (fun i => t < v i) :
          (Finset.univ.filter (fun i => t < v i)).card ≤ n)
      exact (add_le_add hm hn).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le (neg_nonpos.mpr ha))))⟩
  simp only [div_one] at hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

end CornerActualScan
end IsingInAField
