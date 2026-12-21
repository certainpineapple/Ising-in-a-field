import IsingInAField.CriticalSingularHighSubspace

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Singular-value threshold form of the sum inequality, retaining
multiplicities for rectangular matrices. -/
theorem criticalSingular_sum_count (A B : Matrix ι κ ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (criticalSingularHigh (A+B) (s+t)).card ≤
      (criticalSingularHigh A s).card + (criticalSingularHigh B t).card := by
  classical
  let U := criticalSingularHigh (A+B) (s+t)
  let V := criticalSingularHigh A s
  let W := criticalSingularHigh B t
  let P := criticalSingularExpand (A+B) (s+t)
  let L : (U → ℝ) →ₗ[ℝ] (V → ℝ) × (W → ℝ) :=
    ((criticalSingularRestrict A s).comp P).prod ((criticalSingularRestrict B t).comp P)
  have hker (x : U → ℝ) (hx : L x = 0) : x = 0 := by
    by_contra! hn
    have hA : criticalSingularRestrict A s (P x) = 0 := congrArg Prod.fst hx
    have hB : criticalSingularRestrict B t (P x) = 0 := congrArg Prod.snd hx
    have ha := criticalSingular_le_of_restrict_zero A hs (P x) hA
    have hb := criticalSingular_le_of_restrict_zero B ht (P x) hB
    have hc := criticalSingular_expand_lt (A+B) (add_nonneg hs ht) hn
    change (s+t)*‖P x‖ < ‖Matrix.toEuclideanLin (A+B) (P x)‖ at hc
    rw [map_add,LinearMap.add_apply] at hc
    exact (not_lt_of_ge ((norm_add_le _ _).trans (by linarith))) hc
  have hL : Function.Injective L := by
    intro x y h
    apply sub_eq_zero.mp
    exact hker _ (by rw [map_sub,h,sub_self])
  have hh := LinearMap.finrank_le_finrank_of_injective hL
  simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] using hh

end CornerActualScan
end IsingInAField
