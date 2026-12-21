import IsingInAField.CriticalFoldingPeriodicContraction
import IsingInAField.CriticalFoldingEndRayleigh

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- E23 L274 with both horizontal indices open. The word slice is the
chronological product of the same local slices as the physical transfer. -/
theorem criticalFolding_manuscript_end_entries {D m : ℕ} [NeZero D]
    (q : ℝ) (A : Fin m → Bool → Matrix (Fin D) (Fin D) ℂ)
    (i j : Bool) (μ ν : Fin D) :
    let U : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a x =>
      scanMatrixProduct m (fun k => A k (a k)) 0 x
    scanMatrixProduct m (fun k => criticalFoldingB q (A k)) (i,(0,0)) (j,(μ,ν)) =
      ∑ a : Bits m, ∑ b : Bits m,
        U a μ * star (U b ν) * (criticalFoldingWordSlice q a b i j : ℂ) := by
  dsimp only
  rw [criticalFolding_left_endpoint_eq q A i j (μ,ν),Matrix.mul_apply]
  let U : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a x =>
    scanMatrixProduct m (fun k => A k (a k)) 0 x
  rw [Fintype.sum_prod_type (fun p : Bits m×Bits m =>
    criticalFoldingEndFeature q (i,j) p * criticalFoldingEndPair U p (μ,ν))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [criticalFoldingEndFeature,criticalFoldingEndPair,Matrix.of_apply]
  exact mul_comm _ _

/-- E23 L279 with the actual doubled periodic transfer: the paired
column at (a,rev c) is the full Gram entry, and the contraction squared
is its physical Rayleigh form, not merely bounded by a top eigenvalue. -/
theorem criticalFolding_manuscript_end_rayleigh {m J : ℕ} (hm : 0<m)
    (U : Matrix (Bits m) (Fin J) ℂ)
    (hU : ∑ i, ∑ j, Complex.normSq ((Uᴴ*U) i j) = 1) :
    let F := criticalFoldingEndFeature (m:=m) (Real.exp (-2*criticalSquareCoupling))
    let Y := F*criticalFoldingEndPair U
    let T := criticalComplexPhysicalTransfer (m+m)
    let lamMax := criticalPeriodicTopEigenvalue (m+m) criticalSquareCoupling criticalSquareCoupling_pos
    ∃ z : Bits (m+m)→ℂ,
      (∀ a c, z (Fin.append a (fun i => c i.rev))=(U*Uᴴ) a c) ∧
      (∑ h, ∑ j, Complex.normSq (Y h j)) = (dotProduct (star z) (T.mulVec z)).re ∧
      (dotProduct (star z) (T.mulVec z)).re ≤ lamMax*(∑ i, ∑ j, Complex.normSq ((Uᴴ*U) i j)) ∧
      lamMax*(∑ i, ∑ j, Complex.normSq ((Uᴴ*U) i j))=lamMax := by
  classical
  dsimp only
  let q := Real.exp (-2*criticalSquareCoupling)
  let F := criticalFoldingEndFeature (m:=m) q
  let K := criticalFoldingEndKernel F
  let Z (ac : Bits m×Bits m) := (U*Uᴴ) ac.1 ac.2
  let rev : Equiv.Perm (Bits m) := Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)
  let e : Bits m×Bits m ≃ Bits (m+m) :=
    (Equiv.prodCongr (Equiv.refl _) rev).trans (Fin.appendEquiv m m)
  let z (x : Bits (m+m)) := Z (e.symm x)
  let T := criticalComplexPhysicalTransfer (m+m)
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith [criticalSquareCoupling_pos])
  have hq2 : q^2≤1 := by nlinarith [mul_pos hq0 (sub_pos.mpr hq1)]
  have hK (x y : Bits m×Bits m) : K x y = T (e x) (e y) :=
    criticalFolding_end_kernel_physical hm q hq2 x.1 y.1 x.2 y.2
  have hz (x) : z (e x)=Z x := by simp [z]
  have hdot : dotProduct (star Z) (K.mulVec Z) = dotProduct (star z) (T.mulVec z) := by
    change (∑ i, star (Z i) * (∑ j, K i j * Z j)) =
      ∑ i, star (z i) * (∑ j, T i j * z j)
    rw [← e.sum_comp (fun i => star (z i)*(∑ j, T i j * z j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [← e.sum_comp (fun j => T (e i) j * z j)]
    simp only [hz,hK,Pi.star_apply]
  have heq : (∑ h, ∑ j, Complex.normSq ((F*criticalFoldingEndPair U) h j)) =
      (dotProduct (star z) (T.mulVec z)).re := by
    rw [criticalFolding_end_mass_eq_pairing,hdot]
  refine ⟨z,fun a c => hz (a,c),heq,?_,by rw [hU,mul_one]⟩
  rw [← heq,hU,mul_one]
  exact criticalFolding_end_rayleigh hm U hU

end CornerActualScan
end IsingInAField
