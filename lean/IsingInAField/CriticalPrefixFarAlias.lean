import IsingInAField.CriticalPrefixSampledResidual
import IsingInAField.CriticalAffineProfileCount

open Matrix Set

namespace IsingInAField
namespace CornerActualScan

/-- Far term for the prefix, whose frequency is L-r by midpoint-grid
antiperiodicity. -/
noncomputable def criticalPrefixFarAlias (m n p : ℕ) (a : ℂ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let L : ℝ := m+n
    let t : ℝ := ((n : ℝ)+i.val-j.val)/L
    (1/L^p)*(a*criticalPhaseFarPower p (t : ℂ)).re

theorem criticalPrefixFarAlias_count (p : ℕ) (hp : 2 ≤ p) (a : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n d : ℕ,
      (criticalSingularHigh (criticalPrefixFarAlias m n p a) (C*(3/4 : ℝ)^d)).card ≤ d+1 := by
  obtain ⟨C,hC,hP⟩ := criticalPhaseFarPower_geometric p hp a
  refine ⟨C,hC,?_⟩
  intro m n d
  let L : ℝ := m+n
  let x (i : Fin m) : ℝ := (i.val : ℝ)/L
  let y (j : Fin n) : ℝ := ((n : ℝ)-j.val)/L
  have hA :
      criticalPrefixFarAlias m n p a =
        Matrix.of (fun i j => (1/L^p)*(a*criticalPhaseFarPower p ((x i+y j : ℝ) : ℂ)).re) := by
    ext i j
    simp only [criticalPrefixFarAlias,Matrix.of_apply]
    rw [show ((n : ℝ)+i.val-j.val)/((m : ℝ)+n) = x i+y j by
      unfold x y L
      ring]
  rw [hA]
  by_cases h0 : m+n = 0
  · have hn : n=0 := by omega
    subst n
    simp [criticalSingularHigh]
  have hL : 1 ≤ L := by
    unfold L
    exact_mod_cast (by omega : 1 ≤ m+n)
  have hxy (i : Fin m) (j : Fin n) : x i+y j ∈ Icc (0 : ℝ) 1 := by
    have hL₀ := zero_lt_one.trans_le hL
    unfold x y
    rw [← add_div]
    have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
    have hi₀ : (0 : ℝ) ≤ i.val := by positivity
    have hj₀ : (0 : ℝ) ≤ j.val := by positivity
    exact ⟨div_nonneg (by linarith) hL₀.le, (div_le_one hL₀).mpr (by unfold L; linarith)⟩
  refine critical_affine_profile_count _ hC.le (by norm_num) hP x y hxy hL ?_ ?_ (by omega) d <;>
    simp [L]

end CornerActualScan
end IsingInAField
