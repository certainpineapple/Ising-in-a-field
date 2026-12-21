import IsingInAField.CriticalAlternatingMinors
import IsingInAField.CriticalCliffordPermutation
import IsingInAField.CriticalRotatedSign

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private noncomputable def criticalFlavorModeMap (L : ℕ) (b : Bool) :
    (Fin L → ℂ) →ₗ[ℂ] Matrix (Bits L) (Bits L) ℂ where
  toFun f := criticalMajoranaMode f b
  map_add' f g := by
    simp only [criticalMajoranaMode,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [criticalMajoranaMode,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

private theorem criticalFlavorModeMap_basis (L : ℕ) (b : Bool) (i : Fin L) :
    criticalFlavorModeMap L b (Pi.basisFun ℂ (Fin L) i) = criticalMajorana (i,b) := by
  rw [Pi.basisFun_apply]
  change criticalMajoranaMode (Pi.single i 1) b = _
  simp [criticalMajoranaMode,Pi.single_apply,ite_smul]

/-- Factorial-normalized alternating product for any finite family
of one-flavor coefficient vectors. -/
noncomputable def criticalMajoranaWedge {L k : ℕ} (b : Bool) :
    (Fin L → ℂ) [⋀^Fin k]→ₗ[ℂ] Matrix (Bits L) (Bits L) ℂ :=
  (k.factorial : ℂ)⁻¹ •
    ((MultilinearMap.mkPiAlgebraFin ℂ k (Matrix (Bits L) (Bits L) ℂ)).alternatization
      |>.compLinearMap (criticalFlavorModeMap L b))

theorem criticalMajoranaWedge_eq_product {L k : ℕ} (b : Bool) (W : Matrix (Fin k) (Fin L) ℂ)
    (hW : ∀ i j, i ≠ j →
      criticalMajoranaMode (W i) b * criticalMajoranaMode (W j) b =
        -(criticalMajoranaMode (W j) b * criticalMajoranaMode (W i) b)) :
    criticalMajoranaWedge b W = (List.ofFn (fun i => criticalMajoranaMode (W i) b)).prod := by
  let v (i : Fin k) := criticalMajoranaMode (W i) b
  change (k.factorial : ℂ)⁻¹ •
    (MultilinearMap.mkPiAlgebraFin ℂ k (Matrix (Bits L) (Bits L) ℂ)).alternatization v =
    (List.ofFn v).prod
  rw [MultilinearMap.alternatization_apply]
  simp only [MultilinearMap.domDomCongr_apply,MultilinearMap.mkPiAlgebraFin_apply]
  have hs (σ : Equiv.Perm (Fin k)) : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by
    calc
      _ = Equiv.Perm.sign σ * (Equiv.Perm.sign σ)⁻¹ :=
        congrArg (Equiv.Perm.sign σ * ·) (Int.units_inv_eq_self _).symm
      _ = 1 := mul_inv_cancel _
  simp_rw [clifford_ordered_product_perm v hW,smul_smul,hs,one_smul]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k),
    one_smul]

/-- The expansion of an ordered product of distinct rotated Majoranas
has the corresponding real-rotation minors as coefficients. -/
theorem criticalMajoranaWedge_rotated_minors {L k : ℕ}
    (b : Bool) (O : Matrix (Fin L) (Fin L) ℝ) (hO : O * O.transpose = 1)
    (e : Fin k ↪ Fin L) :
    (List.ofFn (fun i => criticalRotatedMajorana O O (e i,b))).prod =
      ∑ J : CriticalColumnSet L k, ((O.submatrix e (criticalColumnOrder J)).det : ℂ) •
        (List.ofFn (fun i => criticalMajorana (criticalColumnOrder J i,b))).prod := by
  let W : Matrix (Fin k) (Fin L) ℂ := (O.submatrix e id).map Complex.ofRealHom
  have hW (i : Fin k) : criticalMajoranaMode (W i) b = criticalRotatedMajorana O O (e i,b) := by
    cases b <;> rfl
  have hanti (i j : Fin k) (hij : i ≠ j) :
      criticalMajoranaMode (W i) b * criticalMajoranaMode (W j) b =
        -(criticalMajoranaMode (W j) b * criticalMajoranaMode (W i) b) := by
    rw [hW,hW]
    exact criticalRotatedMajorana_swap O O hO hO _ _ (by simpa using e.injective.ne hij)
  have he := criticalMajoranaWedge_eq_product b W hanti
  simp_rw [hW] at he
  rw [← he,critical_alternating_eq_minor_sum]
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  · exact (RingHom.map_det Complex.ofRealHom _).symm
  · let A : Matrix (Fin k) (Fin L) ℂ :=
      fun i => Pi.basisFun ℂ (Fin L) (criticalColumnOrder J i)
    have hm (i : Fin k) : criticalMajoranaMode (A i) b =
        criticalMajorana (criticalColumnOrder J i,b) :=
      criticalFlavorModeMap_basis L b (criticalColumnOrder J i)
    have ha (i j : Fin k) (hij : i ≠ j) :
        criticalMajoranaMode (A i) b * criticalMajoranaMode (A j) b =
          -(criticalMajoranaMode (A j) b * criticalMajoranaMode (A i) b) := by
      simp only [hm]
      exact criticalMajorana_swap (by simpa using (criticalColumnOrder J).injective.ne hij)
    change criticalMajoranaWedge b A = _
    simpa only [hm] using criticalMajoranaWedge_eq_product b A ha

end CornerActualScan
end IsingInAField
