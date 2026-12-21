import IsingInAField.CriticalCliffordPermutation
import IsingInAField.CriticalRotatedSign
import Mathlib.LinearAlgebra.Determinant

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private noncomputable def majoranaModeLinear (L : ℕ) (b : Bool) :
    (Fin L → ℂ) →ₗ[ℂ] Matrix (Bits L) (Bits L) ℂ where
  toFun f := criticalMajoranaMode f b
  map_add' f g := by
    simp only [criticalMajoranaMode,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [criticalMajoranaMode,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

private theorem majoranaMode_basisFun (L : ℕ) (b : Bool) (i : Fin L) :
    majoranaModeLinear L b (Pi.basisFun ℂ (Fin L) i) = criticalMajorana (i,b) := by
  rw [Pi.basisFun_apply]
  change criticalMajoranaMode (Pi.single i 1) b = _
  simp [criticalMajoranaMode,Pi.single_apply,ite_smul]

private theorem clifford_alternatization_eq_factorial {L : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    (v : Fin L → R) (hv : ∀ i j, i ≠ j → v i * v j = -(v j * v i)) :
    (MultilinearMap.mkPiAlgebraFin ℂ L R).alternatization v =
      (L.factorial : ℂ) • (List.ofFn v).prod := by
  rw [MultilinearMap.alternatization_apply]
  simp only [MultilinearMap.domDomCongr_apply,MultilinearMap.mkPiAlgebraFin_apply]
  have hs (σ : Equiv.Perm (Fin L)) : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by
    calc
      _ = Equiv.Perm.sign σ * (Equiv.Perm.sign σ)⁻¹ :=
        congrArg (Equiv.Perm.sign σ * ·) (Int.units_inv_eq_self _).symm
      _ = 1 := mul_inv_cancel _
  simp_rw [clifford_ordered_product_perm v hv,smul_smul,hs,one_smul]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

private theorem alternating_map_rows {L : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : (Fin L → ℂ) [⋀^Fin L]→ₗ[ℂ] M) (R : Matrix (Fin L) (Fin L) ℂ) :
    F (fun i => R i) = R.det • F (Pi.basisFun ℂ (Fin L)) := by
  let e := Pi.basisFun ℂ (Fin L)
  let g : ℂ →ₗ[ℂ] M := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (F e)
  let G := g.compAlternatingMap e.det
  have hG : F = G := by
    refine Basis.ext_alternating e fun i hi => ?_
    let σ : Equiv.Perm (Fin L) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change F (e ∘ σ) = G (e ∘ σ)
    rw [F.map_perm (fun j => e j) σ,G.map_perm (fun j => e j) σ]
    congr 1
    simp [G,g,Basis.det_self]
  have he : e.det (fun i => R i) = R.det := Pi.basisFun_det_apply _
  calc
    F (fun i => R i) = G (fun i => R i) := congrFun (congrArg DFunLike.coe hG) _
    _ = _ := by
      change e.det (fun i => R i) • F e = _
      rw [he]

/-- An orthogonal row rotation multiplies the ordered volume product
of one Majorana flavor by the determinant of the rotation. -/
theorem criticalRotatedMajorana_ordered_product (L : ℕ) (R : Matrix (Fin L) (Fin L) ℝ)
    (hR : R * R.transpose = 1) (b : Bool) :
    (List.ofFn (fun j => criticalRotatedMajorana R R (j,b))).prod =
      (R.det : ℂ) • (List.ofFn (fun j => criticalMajorana (j,b))).prod := by
  let A := (MultilinearMap.mkPiAlgebraFin ℂ L (Matrix (Bits L) (Bits L) ℂ)).alternatization
  let F := A.compLinearMap (majoranaModeLinear L b)
  let e := Pi.basisFun ℂ (Fin L)
  let Q : Matrix (Fin L) (Fin L) ℂ := R.map Complex.ofRealHom
  let w : Fin L → Matrix (Bits L) (Bits L) ℂ := fun j => criticalRotatedMajorana R R (j,b)
  let v : Fin L → Matrix (Bits L) (Bits L) ℂ := fun j => criticalMajorana (j,b)
  have hw (i j : Fin L) (hij : i ≠ j) : w i * w j = -(w j * w i) :=
    criticalRotatedMajorana_swap R R hR hR _ _ (by simpa using hij)
  have hv (i j : Fin L) (hij : i ≠ j) : v i * v j = -(v j * v i) :=
    criticalMajorana_swap (by simpa using hij)
  have hw' : (fun j => majoranaModeLinear L b (Q j)) = w := by
    funext j
    cases b <;> rfl
  have hv' : (fun j => majoranaModeLinear L b (e j)) = v := by
    funext j
    exact majoranaMode_basisFun L b j
  have hDet : Q.det = (R.det : ℂ) := (RingHom.map_det Complex.ofRealHom R).symm
  have h := alternating_map_rows F Q
  change A (fun j => majoranaModeLinear L b (Q j)) = Q.det • A (fun j => majoranaModeLinear L b (e j)) at h
  rw [hw',hv',hDet] at h
  have hα : A w = (L.factorial : ℂ) • (List.ofFn w).prod := clifford_alternatization_eq_factorial w hw
  have hβ : A v = (L.factorial : ℂ) • (List.ofFn v).prod := clifford_alternatization_eq_factorial v hv
  rw [hα,hβ,smul_comm (R.det : ℂ) (L.factorial : ℂ)] at h
  have hne : (L.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
  have hi := congrArg (((L.factorial : ℂ)⁻¹) • ·) h
  simpa only [smul_smul,← mul_assoc,inv_mul_cancel₀ hne,one_mul,one_smul,w,v] using hi

end CornerActualScan
end IsingInAField
