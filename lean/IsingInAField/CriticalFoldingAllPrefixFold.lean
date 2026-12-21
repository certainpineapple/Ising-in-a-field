import IsingInAField.CriticalFoldingUniformGauge
import IsingInAField.CriticalFoldingPaddedEndpoints
import IsingInAField.CriticalFoldingBalancedFold

open Matrix
open scoped BigOperators Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

/-- The manuscript's folding inequality for an actual normalized vector
of prefix Schmidt rank at most D at every cut. -/
theorem criticalFolding_allPrefix_bound {D m k : ℕ}
    (hm : 0<m) (hD : 0<D)
    (φ : Bits (m+k+m)→ℂ) (hφ : ∑ a, Complex.normSq (φ a)=1)
    (hr : ∀ i (hi : i≤m+k+m), (criticalFoldingCutAt φ i hi).rank≤D) :
    (dotProduct (star φ) ((criticalComplexPhysicalTransfer (m+k+m)).mulVec φ)).re ≤
      criticalTrialFD D (Real.exp (-2*criticalSquareCoupling))^k *
        criticalPeriodicTopEigenvalue (m+m) criticalSquareCoupling criticalSquareCoupling_pos := by
  classical
  letI : NeZero D := ⟨hD.ne'⟩
  let U := criticalFoldingPaddedLeft φ hr
  let V := criticalFoldingPaddedRight φ hr
  obtain ⟨A,hU,hV,hB⟩ := criticalFolding_uniform_gauge φ hφ hr
  obtain ⟨⟨s,hs,hsU⟩,⟨t,ht,htV⟩,hf⟩ := criticalFolding_padded_endpoints φ hφ hr
  let left (i : Fin m) := A (Fin.castAdd m (Fin.castAdd k i))
  let middle (i : Fin k) := A (Fin.castAdd m (Fin.natAdd m i))
  let right (i : Fin m) := A (Fin.natAdd (m+k) i)
  have hsplit : Fin.append (Fin.append left middle) right = A := by
    have he : Fin.append left middle = fun i : Fin (m+k) => A (Fin.castAdd m i) :=
      Fin.append_castAdd_natAdd (f := fun i : Fin (m+k) => A (Fin.castAdd m i))
    rw [he]
    exact Fin.append_castAdd_natAdd
  have hU' := criticalFolding_prefix_frames_scaled A s U hsU
    (fun i hi a b z => (hU i hi a b z).symm)
  have hV' := criticalFolding_suffix_frames_scaled A t V htV
    (fun n hn a b z => (hV n hn b z a).symm)
  apply criticalFolding_balanced_frames_fold hm hD left right middle U V φ s t hs ht
  · simpa only [hsplit] using hU'
  · simpa only [hsplit] using hV'
  · exact criticalFolding_padded_left_mass φ hφ hr m (by omega)
  · exact criticalFolding_padded_right_mass φ hφ hr m (by omega)
  · exact htV
  · exact hf
  · intro i
    exact hB _

end CornerActualScan
end IsingInAField
