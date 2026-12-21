import IsingInAField.CriticalEqualArcCanonicalRenyiLimit

open Filter Matrix
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

private theorem criticalEqualArcCut_renyi_bridge :
    ∃ L₀ : ℕ, ∀ (m n : ℕ), 0 < m*n → L₀ ≤ m*n+m*n →
      ∀ (w : Bits (m*n+m*n) → ℂ),
        (∑ j, star (w j)*w j = 1) →
        (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (m*n+m*n))).mulVec w =
          (criticalPhysicalGridValue (m*n+m*n) true : ℂ) • w →
        ∀ α : ℝ,
          criticalPhysicalCutRenyi (criticalEqualArcOldOrder m n).symm w α =
            ∑ j, criticalCrossRenyi α (criticalEqualArcPhysicalModes m n j) := by
  obtain ⟨L₀,h⟩ := criticalPeriodicCut_renyi_canonical
  refine ⟨L₀,?_⟩
  intro m n hp hL w hw hW α
  let q := m*n
  let σ := (criticalEqualArcOldOrder m n).symm
  change L₀ ≤ q+q at hL
  change 0 < q at hp
  change criticalPhysicalCutRenyi σ w α = ∑ j, criticalCrossRenyi α (criticalPhysicalCrossModes σ j)
  have hh (p q : ℕ) (hp : 0 < p) (hL : L₀ ≤ p+q)
      (σ : Equiv.Perm (Fin (p+q))) (w : Bits (p+q) → ℂ)
      (hw : ∑ j, star (w j)*w j = 1)
      (hW : (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (p+q))).mulVec w =
        (criticalPhysicalGridValue (p+q) true : ℂ) • w) :
      criticalPhysicalCutRenyi σ w α = ∑ j, criticalCrossRenyi α (criticalPhysicalCrossModes σ j) := by
    cases p with
    | zero => omega
    | succ p => exact h p q hL σ w hw hW α
  exact hh q q hp hL σ w hw hW

/-- For fixed m≥1, the actual reordered reduced density matrix of the
normalized top state has the manuscript alternating Rényi coefficient
m(1+1/α)/12 when divided by log L, L=2mn. The hypotheses only require
top-state normalization and eigenvalue selection at eventually large n. -/
theorem criticalEqualArcPhysical_renyi_limit {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    {m : ℕ} (hm : 0 < m) (w : (n : ℕ) → Bits (m*n+m*n) → ℂ)
    (hw : ∀ᶠ n in atTop, (∑ j, star (w n j)*w n j = 1) ∧
      (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (m*n+m*n))).mulVec (w n) =
        (criticalPhysicalGridValue (m*n+m*n) true : ℂ) • w n) :
    Tendsto (fun n : ℕ => criticalPhysicalCutRenyi (criticalEqualArcOldOrder m n).symm (w n) α /
      Real.log ((m*n+m*n : ℕ) : ℝ))
      atTop (𝓝 ((m : ℝ)*((1+1/α)/12))) := by
  obtain ⟨L₀,hL₀⟩ := criticalEqualArcCut_renyi_bridge
  let L (n : ℕ) := m*n+m*n
  let c := 2*(m : ℝ)
  have hc : 0 < c := by
    have h : (0 : ℝ) < m := by exact_mod_cast hm
    unfold c
    positivity
  have hnorm : Tendsto (fun n : ℕ => Real.log (n : ℝ)/Real.log (L n : ℝ)) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun n : ℕ => Real.log c/Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hs := (hsmall.const_add 1).inv₀ (by norm_num)
    simp only [add_zero,inv_one] at hs
    apply hs.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hz : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    have hcc : (L n : ℝ) = c*n := by unfold L c; push_cast; ring
    rw [hcc,Real.log_mul hc.ne' (by exact_mod_cast (show n ≠ 0 by omega))]
    change (1+Real.log c/Real.log (n : ℝ))⁻¹ = _
    have he : (1+Real.log c/Real.log (n : ℝ)) =
        (Real.log (n : ℝ)+Real.log c)/Real.log (n : ℝ) := by
      rw [add_div,div_self hz]
    rw [he,inv_div,add_comm (Real.log (n : ℝ))]
  have h := (criticalEqualArcCanonical_renyi_limit hα hα₁ m).mul hnorm
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [hw,eventually_ge_atTop (max 2 L₀)] with n hw' hn
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hp : 0 < m*n := Nat.mul_pos hm (by omega)
  have hL : L₀ ≤ L n := by
    have hmn : n ≤ m*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ m by omega)
    unfold L
    have h := (le_max_right 2 L₀).trans hn
    omega
  have hlog : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  change ((∑ i, criticalCrossRenyi α (criticalEqualArcPhysicalModes m n i))/Real.log (n : ℝ)) *
      (Real.log (n : ℝ)/Real.log (L n : ℝ)) = _
  rw [hL₀ m n hp hL (w n) hw'.1 hw'.2 α]
  field_simp [hlog]
  simp only [L,Nat.cast_add,Nat.cast_mul]

end CornerActualScan
end IsingInAField
