import IsingInAField.CriticalPhysicalCutRenyi
import IsingInAField.CriticalSingularTranspose

open Matrix Set

namespace IsingInAField
namespace CornerActualScan

/-- Canonical left singular values of the physical crossing block,
with exactly one coordinate for each retained site. -/
noncomputable def criticalPhysicalCrossModes {m n : ℕ} (σ : Equiv.Perm (Fin (m+n))) :
    Fin m → ℝ := criticalRightSingularValue (criticalReorderedPhaseCross σ).transpose

theorem criticalPhysicalCrossModes_multiset {m n : ℕ} (σ : Equiv.Perm (Fin (m+n)))
    (U : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ)
    (hU : U*U.transpose = 1) (hs : ∀ j, 0 ≤ s j)
    (hdiag : U*(criticalReorderedPhaseCross σ*(criticalReorderedPhaseCross σ).transpose)*U.transpose =
      diagonal (fun j => (s j)^2)) :
    Finset.univ.val.map (criticalPhysicalCrossModes σ) = Finset.univ.val.map s := by
  classical
  let C := criticalReorderedPhaseCross σ
  let G := criticalRightGram C.transpose
  have hG : G = C*C.transpose := by simp [G,criticalRightGram,Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU' := Matrix.mul_eq_one_comm.mp hU
  have hd : star U.transpose * G * U.transpose = diagonal (fun j => (s j)^2) := by
    rw [hG,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose]
    exact hdiag
  have hχ := criticalOrthogonal_charpoly_roots
    (U := U.transpose) (by simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose] using hU')
    (by simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose] using hU) hd
  have he := (criticalHermitian_charpoly_roots (criticalRightGram_posSemidef C.transpose).isHermitian).symm.trans hχ
  have hm := congrArg (Multiset.map Real.sqrt) he
  simpa only [Multiset.map_map,Function.comp_def,criticalPhysicalCrossModes,
    criticalRightSingularValue,Real.sqrt_sq (hs _)] using hm

theorem criticalPhysicalCrossModes_mem {m n : ℕ} (hL : 0 < m+n)
    (σ : Equiv.Perm (Fin (m+n))) (i : Fin m) :
    criticalPhysicalCrossModes σ i ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨U,V,v,hU,hV,hv,_,hC⟩ := criticalReorderedPhase_prefix_svd hL σ
  let s (j : Fin m) := Real.sqrt (1-(v j)^2)
  have hs (j : Fin m) : (s j)^2 = 1-(v j)^2 := Real.sq_sqrt (by nlinarith [(hv j).1,(hv j).2])
  have hs₀ (j : Fin m) : 0 ≤ s j := Real.sqrt_nonneg _
  have hs₁ (j : Fin m) : s j ≤ 1 := by nlinarith [hs j, hs₀ j,sq_nonneg (v j)]
  have hm := criticalPhysicalCrossModes_multiset σ U s hU hs₀ (by simp only [hs]; exact hC)
  have hh : criticalPhysicalCrossModes σ i ∈ Finset.univ.val.map s := by
    rw [← hm]
    exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hh
  rw [← hj]
  exact ⟨hs₀ j,hs₁ j⟩

theorem criticalPhysicalCrossModes_count {m n : ℕ}
    (σ : Equiv.Perm (Fin (m+n))) {t : ℝ} (ht : 0 ≤ t) :
    (Finset.univ.filter (fun i => t < criticalPhysicalCrossModes σ i)).card =
      (criticalSingularHigh (criticalReorderedPhaseCross σ) t).card :=
  criticalSingularHigh_transpose _ ht

theorem criticalPeriodicCut_renyi_canonical :
    ∃ L₀ : ℕ, ∀ (m n : ℕ), L₀ ≤ (m+1)+n →
      ∀ (σ : Equiv.Perm (Fin ((m+1)+n))) (w : Bits ((m+1)+n) → ℂ),
        (∑ j, star (w j)*w j = 1) →
        (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer ((m+1)+n))).mulVec w =
          (criticalPhysicalGridValue ((m+1)+n) true : ℂ) • w →
        ∀ α : ℝ, criticalPhysicalCutRenyi σ w α = ∑ j, criticalCrossRenyi α (criticalPhysicalCrossModes σ j) := by
  obtain ⟨L₀,h⟩ := criticalPeriodicCut_finite_renyi
  refine ⟨L₀,?_⟩
  intro m n hL σ w hw hW α
  obtain ⟨U,s,hU,hs,hdiag,hR⟩ := h m n hL σ w hw hW
  have hm := criticalPhysicalCrossModes_multiset σ U s hU (fun i => (hs i).1) hdiag
  have he := congrArg (fun a : Multiset ℝ => (a.map (criticalCrossRenyi α)).sum) hm
  simp only [Multiset.map_map,Function.comp_def] at he
  rw [hR]
  exact he.symm

end CornerActualScan
end IsingInAField
