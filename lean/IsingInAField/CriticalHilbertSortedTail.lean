import IsingInAField.CriticalHilbertExponentialCount

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- The actual Hilbert corner singular values, in any decreasing
enumeration, obey the exponential tail bound of the entropy estimate. -/
theorem criticalHilbertCorner_sorted_tail {n : ℕ} (e : Equiv.Perm (Fin n))
    (h : Antitone (((criticalHilbertCorner_posSemidef n).isHermitian.eigenvalues) ∘ e))
    (r : Fin n) :
    ((criticalHilbertCorner_posSemidef n).isHermitian.eigenvalues (e r)) ≤
      (8/Real.pi)*Real.exp (-(Real.log 2)^2*(r.val : ℝ)/Real.log (2*n)) := by
  classical
  by_contra! hr
  let K := (8/Real.pi)*Real.exp (-(Real.log 2)^2*(r.val : ℝ)/Real.log (2*n))
  let hH := (criticalHilbertCorner_posSemidef n).isHermitian
  let S := Finset.univ.filter (fun j : Fin n => K < hH.eigenvalues j)
  let f (j : Fin (r.val+1)) : Fin n := ⟨j.val, by omega⟩
  have hf : Function.Injective f := fun i j hij => Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)
  let F : Fin (r.val+1) ↪ Fin n := ⟨e ∘ f, e.injective.comp hf⟩
  have hmap : Finset.univ.map F ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hr.trans_le (h (show f j ≤ r by change j.val ≤ r.val; omega))⟩
  have hc := Finset.card_le_card hmap
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hc
  have hcn : S.card ≤ r.val := criticalHilbertCorner_exponential_count (by omega) r.val
  omega

end CornerActualScan
end IsingInAField
