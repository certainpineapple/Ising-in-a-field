import IsingInAField.CriticalPrefixCoreEntries
import IsingInAField.CriticalPrefixSampledCount
import IsingInAField.CriticalPrefixCosecantApproximation

open Matrix

namespace IsingInAField
namespace CornerActualScan

theorem criticalPrefixCross_eq_sampled (m n : ℕ) :
    criticalReorderedPhaseCross (Equiv.refl (Fin (m+n))) =
      Matrix.reindex Fin.revPerm (Equiv.refl _) (criticalInterfaceHilbert m n) +
      Matrix.reindex (Equiv.refl _) Fin.revPerm (criticalInterfaceHilbert m n) +
      criticalPrefixCosecantRemainder m n + criticalPrefixSampledMatrix m n := by
  ext i j
  have h := congrArg Complex.re (criticalPrefix_cross_hilbert_split i j)
  simp only [Complex.ofReal_re,Complex.add_re] at h
  have he : (i.val : ℤ)-(m+j.val : ℕ) = -criticalPrefixDirectedDistance i j := by
    unfold criticalPrefixDirectedDistance
    push_cast
    ring
  rw [he] at h
  exact h

theorem criticalPrefixCross_matrix_remainder {m n : ℕ} (hn : m ≤ n) :
    let h₀ : 2*(m/2) ≤ m := by omega
    let h₁ : 2*(m/2) ≤ n := by omega
    let A := criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))
    let E := criticalInterfaceRowResidual m n + criticalInterfaceColResidual (show m/2 ≤ n by omega)
    A - criticalPrefixHilbertCore h₀ h₁ =
      Matrix.reindex Fin.revPerm (Equiv.refl _) E +
      Matrix.reindex (Equiv.refl _) Fin.revPerm E +
      criticalPrefixCosecantRemainder m n + criticalPrefixSampledMatrix m n := by
  dsimp only
  ext i j
  have hH (x : Fin m) (y : Fin n) := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M x y)
    (criticalInterface_split (show m/2 ≤ n by omega))
  rw [criticalPrefixCross_eq_sampled,Matrix.sub_apply,criticalPrefixHilbertCore_entry]
  simp only [Matrix.add_apply,Matrix.reindex_apply,Equiv.refl_symm, Equiv.refl_apply] at *
  change (criticalInterfaceHilbert m n i.rev j + criticalInterfaceHilbert m n i j.rev +
    criticalPrefixCosecantRemainder m n i j + criticalPrefixSampledMatrix m n i j) - _ = _
  rw [hH i.rev j,hH i j.rev]
  have hr {l : ℕ} (x : Fin l) : Fin.revPerm.symm x = x.rev := rfl
  simp only [Matrix.submatrix_apply,hr,Equiv.refl_apply,Matrix.add_apply]
  ring

/-- The difference between the physical cross block and the two
disjoint Hilbert cores satisfies the uniform residual count bound. -/
theorem criticalPrefixCross_remainder_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) {t : ℝ},
      0 < t → t ≤ 1 →
      let A := criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))
      let H := criticalPrefixHilbertCore (show 2*(m/2) ≤ m by omega)
        (show 2*(m/2) ≤ n by omega)
      ((criticalSingularHigh (A-H) t).card : ℝ) ≤ C*t^(-η) := by
  let V := {v : ℕ × ℕ // 2 ≤ v.1 ∧ v.1 ≤ v.2}
  let E (v : V) := criticalInterfaceRowResidual v.val.1 v.val.2 +
    criticalInterfaceColResidual (show v.val.1/2 ≤ v.val.2 by
      have := v.property.2
      omega)
  have h₀ : CriticalSingularHasPowerBound η
      (fun v : V => criticalInterfaceRowResidual v.val.1 v.val.2) := by
    apply CriticalSingularHasPowerBound.of_geometric_positive
      (C := 2/Real.pi) (q := 1/3) hη (by positivity) (by norm_num) (by norm_num) (D := 1) (P := 1)
    intro v d
    simpa using (criticalInterfaceRowResidual_count v.property.1 v.val.2 d).trans (Nat.le_succ d)
  have h₁ : CriticalSingularHasPowerBound η
      (fun v : V => criticalInterfaceColResidual
        (show v.val.1/2 ≤ v.val.2 by have := v.property.2; omega)) := by
    apply CriticalSingularHasPowerBound.of_geometric_positive
      (C := 2/Real.pi) (q := 1/3) hη (by positivity) (by norm_num) (by norm_num) (D := 1) (P := 1)
    intro v d
    simpa using (criticalInterfaceColResidual_count v.property.1
      (show v.val.1/2 ≤ v.val.2 by have := v.property.2; omega) d).trans (Nat.le_succ d)
  have hE : CriticalSingularHasPowerBound η E := h₀.add h₁
  have hc : CriticalSingularHasPowerBound η (fun v : V => criticalPrefixCosecantRemainder v.val.1 v.val.2) := by
    obtain ⟨C,hC,h⟩ := criticalPrefixCosecantRemainder_count
    apply CriticalSingularHasPowerBound.of_geometric_positive
      (q := 3/4) hη hC (by norm_num) (by norm_num) (D := 1) (P := 1)
    intro v d
    simpa using h v.val.1 v.val.2 d
  have hs : CriticalSingularHasPowerBound η (fun v : V => criticalPrefixSampledMatrix v.val.1 v.val.2) := by
    obtain ⟨C,hC,h⟩ := criticalPrefixSampledMatrix_power_bound hη
    exact ⟨C,hC,fun v => h v.val⟩
  obtain ⟨C,hC,h⟩ := (((hE.reindex (fun _ => Fin.revPerm) (fun _ => Equiv.refl _)).add
    (hE.reindex (fun _ => Equiv.refl _) (fun _ => Fin.revPerm))).add hc).add hs
  refine ⟨C,hC,?_⟩
  intro m n hm hn t ht ht₁
  dsimp only
  rw [criticalPrefixCross_matrix_remainder hn]
  exact h ⟨(m,n),hm,hn⟩ t ht ht₁

end CornerActualScan
end IsingInAField
