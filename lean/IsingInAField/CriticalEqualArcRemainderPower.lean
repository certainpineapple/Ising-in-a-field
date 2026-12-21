import IsingInAField.CriticalEqualArcCornerResidual
import IsingInAField.CriticalArcEmbedBlock

open Matrix

namespace IsingInAField
namespace CornerActualScan

theorem criticalEqualArcCornerResidual_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n s : ℕ}, 2 ≤ n → (s=0 ∨ n ≤ s) → ∀ {t : ℝ},
      0 < t → t ≤ 1 →
      ((criticalSingularHigh (criticalEqualArcCornerResidual s n) t).card : ℝ) ≤ C*t^(-η) := by
  let V := {n : ℕ // 2 ≤ n}
  have hR : CriticalSingularHasPowerBound η (fun n : V => criticalInterfaceRowResidual n.val n.val) := by
    apply CriticalSingularHasPowerBound.of_geometric_positive
      (C := 2/Real.pi) (q := 1/3) hη (by positivity) (by norm_num) (by norm_num) (D := 1) (P := 1)
    intro n d
    simpa using (criticalInterfaceRowResidual_count n.property n.val d).trans (Nat.le_succ d)
  have hL : CriticalSingularHasPowerBound η
      (fun n : V => criticalInterfaceColResidual (show n.val/2 ≤ n.val by omega)) := by
    apply CriticalSingularHasPowerBound.of_geometric_positive
      (C := 2/Real.pi) (q := 1/3) hη (by positivity) (by norm_num) (by norm_num) (D := 1) (P := 1)
    intro n d
    simpa using (criticalInterfaceColResidual_count n.property
      (show n.val/2 ≤ n.val by omega) d).trans (Nat.le_succ d)
  obtain ⟨K₀,hK₀,h₀⟩ := hR.add hL
  obtain ⟨K₁,hK₁,h₁⟩ := criticalEqualArcShiftedPole_power hη
  refine ⟨max K₀ K₁,le_trans hK₀ (le_max_left _ _),?_⟩
  intro n s hn hs t ht ht₁
  rcases hs with rfl | hs
  · rw [criticalEqualArcCornerResidual, if_pos rfl]
    exact (h₀ ⟨n,hn⟩ t ht ht₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _))
  · rw [criticalEqualArcCornerResidual, if_neg (show s≠0 by omega)]
    exact (h₁ (show 0 < n by omega) hs ht ht₁).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))

/-- Each signed block of the actual cross matrix minus its cores
inherits a power-count bound. -/
theorem criticalEqualArcResidualBlock_power {η : ℝ} (hη : 0 < η) {m : ℕ} (a b : Fin m) :
    CriticalSingularHasPowerBound η (fun n : {n : ℕ // 2 ≤ n} =>
      (criticalEqualArcCross m n.val -
        criticalEqualArcHilbertCore m n.val (n.val/2) (show 2*(n.val/2) ≤ n.val by omega)).submatrix
        (fun i => (a,i)) (fun j => (b,j))) := by
  let V := {n : ℕ // 2 ≤ n}
  let e := criticalEqualArcOffset a b
  let ε : ℝ := if a.val ≤ b.val then 1 else -1
  have he := criticalEqualArcOffset_bounds a b
  change 1 ≤ e ∧ e < 2*m at he
  obtain ⟨C,hC,h⟩ := criticalEqualArcCornerResidual_power hη
  have hShift (s : ℕ) : CriticalSingularHasPowerBound η
      (fun n : V => criticalEqualArcCornerResidual (s*n.val) n.val) := by
    refine ⟨C,hC,?_⟩
    intro n t ht ht₁
    refine h n.property ?_ ht ht₁
    by_cases hs : s=0
    · left; simp [hs]
    · right
      simpa using Nat.mul_le_mul_right n.val (show 1 ≤ s by omega)
  have hF := (hShift (e-1)).reindex (fun _ => Fin.revPerm) (fun _ => Equiv.refl _)
  have hB := (hShift (2*m-e-1)).reindex (fun _ => Equiv.refl _) (fun _ => Fin.revPerm)
  have hR : CriticalSingularHasPowerBound η
      (fun n : V => criticalEqualArcRegularBlock n.val a b) := by
    obtain ⟨K,hK,h⟩ := criticalEqualArcRegularBlock_power hη
    exact ⟨K,hK,fun n t ht ht₁ => h n.val a b ht ht₁⟩
  have hFB := ((hF.add hB).smul hη.le ε).add hR
  convert hFB using 1
  funext n
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.reindex_apply,Equiv.refl_symm, Equiv.refl_apply]
  have hr (x : Fin n.val) : Fin.revPerm.symm x = x.rev := rfl
  rw [hr,hr]
  exact criticalEqualArcCross_sub_core_entry a b i j

/-- Full power-count version of the alternating-arc remainder estimate
for each fixed number m of selected arcs. -/
theorem criticalEqualArcCross_remainder_power {η : ℝ} (hη : 0 < η) (m : ℕ) :
    CriticalSingularHasPowerBound η (fun n : {n : ℕ // 2 ≤ n} =>
      criticalEqualArcCross m n.val -
        criticalEqualArcHilbertCore m n.val (n.val/2) (show 2*(n.val/2) ≤ n.val by omega)) := by
  classical
  let V := {n : ℕ // 2 ≤ n}
  let R (n : V) := criticalEqualArcCross m n.val -
        criticalEqualArcHilbertCore m n.val (n.val/2) (show 2*(n.val/2) ≤ n.val by omega)
  let D (ab : Fin m × Fin m) (n : V) := criticalArcEmbedBlock ab.1 ab.2
    ((R n).submatrix (fun i => (ab.1,i)) (fun j => (ab.2,j)))
  have hD (ab : Fin m × Fin m) : CriticalSingularHasPowerBound η (D ab) := by
    obtain ⟨C,hC,h⟩ := criticalEqualArcResidualBlock_power hη ab.1 ab.2
    refine ⟨C,hC,fun n t ht ht₁ => ?_⟩
    dsimp only [D]
    rw [criticalArcEmbedBlock_count _ _ _ ht.le]
    exact h n t ht ht₁
  change CriticalSingularHasPowerBound η R
  have hsum : R = fun n => ∑ ab : Fin m × Fin m, D ab n := by
    funext n
    exact criticalArcEmbedBlock_sum (R n)
  rw [hsum]
  exact CriticalSingularHasPowerBound.sum _ (fun ab _ => hD ab)

end CornerActualScan
end IsingInAField
