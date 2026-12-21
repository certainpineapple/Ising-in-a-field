import IsingInAField.CriticalPhysicalFiniteOverlap
import IsingInAField.CriticalPhysicalTopProjector

open Matrix Filter
open scoped Topology ComplexOrder

namespace IsingInAField
namespace CornerActualScan

theorem criticalUnitary_dot_preserve {B : Type*} [Fintype B] [DecidableEq B]
    (U : Matrix B B ℂ) (hU : Uᴴ*U=1) (v w : B → ℂ) :
    dotProduct (star (U.mulVec v)) (U.mulVec w) = dotProduct (star v) w := by
  rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,hU,vecMul_one]

theorem criticalUnitary_basis_dot {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : M.IsHermitian) (i j : B) :
    dotProduct (star (⇑(hM.eigenvectorBasis i) : B → ℂ)) (⇑(hM.eigenvectorBasis j) : B → ℂ) =
      if i=j then 1 else 0 := by
  let U : Matrix B B ℂ := hM.eigenvectorUnitary
  have hU : Uᴴ*U=1 := by
    simpa only [U,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hM.eigenvectorUnitary
  rw [← Matrix.IsHermitian.eigenvectorUnitary_mulVec,← Matrix.IsHermitian.eigenvectorUnitary_mulVec]
  change dotProduct (star (U.mulVec (Pi.single i 1))) (U.mulVec (Pi.single j 1)) = _
  rw [criticalUnitary_dot_preserve U hU]
  by_cases h : i=j
  · subst j
    rw [dotProduct_single_one]
    simp [Pi.star_apply]
  · rw [dotProduct_single_one]
    simp [Pi.star_apply,Pi.single_eq_of_ne (Ne.symm h),h]

private theorem criticalOuter_mulVec {B : Type*} [Fintype B] (v w : B → ℂ) :
    (vecMulVec v (fun i => star (v i))).mulVec w = (dotProduct (star v) w) • v := by
  funext i
  simp only [Matrix.mulVec,Matrix.vecMulVec_apply,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.star_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem criticalHermitian_find_index {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : M.IsHermitian) (z : ℝ) (v : B → ℂ)
    (hv : v≠0) (he : M.mulVec v=(z : ℂ) • v) :
    ∃ i, hM.eigenvalues i=z := by
  let U : Matrix B B ℂ := hM.eigenvectorUnitary
  have hU : Uᴴ*U=1 := by
    simpa only [U,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU' := Matrix.mul_eq_one_comm.mp hU
  let d (i : B) : ℂ := hM.eigenvalues i
  have hD : Uᴴ*M*U=diagonal d := by
    simpa only [U,d,Matrix.star_eq_conjTranspose,Function.comp_apply] using hM.star_mul_self_mul_eq_diagonal
  let u := Uᴴ.mulVec v
  have hu : u≠0 := by
    intro hh
    apply hv
    have hh' := congrArg U.mulVec hh
    simpa [u,Matrix.mulVec_mulVec,hU'] using hh'
  have hdiag : (diagonal d).mulVec u = (z : ℂ) • u := by
    rw [← hD,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    change Uᴴ.mulVec (M.mulVec (U.mulVec (Uᴴ.mulVec v))) = _
    have hh : U.mulVec (Uᴴ.mulVec v)=v := by rw [Matrix.mulVec_mulVec,hU',one_mulVec]
    rw [hh,he,Matrix.mulVec_smul]
  have hex : ∃ i, u i≠0 := Function.ne_iff.mp hu
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,Complex.ofReal_injective (mul_right_cancel₀ hi ?_)⟩
  simpa [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul,d] using congrFun hdiag i

noncomputable def physicalRotationComplex (L : ℕ) : Matrix (Bits L) (Bits L) ℂ :=
  Complex.ofRealHom.mapMatrix (cornerBitTensor (fun _ : Fin L =>
    criticalBitRotation (Real.exp (-2*criticalSquareCoupling))))

theorem physicalRotation_isUnitary (L : ℕ) :
    (physicalRotationComplex L)ᴴ * physicalRotationComplex L = 1 := by
  let R := cornerBitTensor (fun _ : Fin L => criticalBitRotation (Real.exp (-2*criticalSquareCoupling)))
  have hr : R.transpose*R=1 := (criticalPeriodicTransfer_eq_pauli L).1
  have he : (Complex.ofRealHom.mapMatrix R)ᴴ = Complex.ofRealHom.mapMatrix R.transpose := by
    ext a b
    simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,Complex.star_def]
  unfold physicalRotationComplex
  change (Complex.ofRealHom.mapMatrix R)ᴴ * Complex.ofRealHom.mapMatrix R = _
  rw [he,← map_mul,hr,map_one]

theorem physicalRotation_similar (L : ℕ) :
    Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer L) =
      (physicalRotationComplex L)ᴴ * criticalComplexPhysicalTransfer L * physicalRotationComplex L := by
  unfold criticalPeriodicRotatedTransfer physicalRotationComplex criticalComplexPhysicalTransfer
  simp only [map_mul]
  congr 2
  ext a b
  simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,Complex.star_def]

/-- The actual unrotated finite transfer has one leading orthonormal
eigen-index and every remaining index is bounded by the exact physical
runner-up, which is itself attained. The proof transports the already
verified rank-one Majorana projector, rather than assuming simplicity. -/
theorem criticalPhysicalTopIndex_eventually :
    ∀ᶠ n : ℕ in atTop,
      let L := n+2
      let h := criticalComplexPhysicalTransfer_posSemidef L
      let d := h.isHermitian.eigenvalues
      ∃ i j : Bits L, i≠j ∧
        d i=criticalPhysicalGridValue L true ∧ d j=criticalPhysicalGridValue L false ∧
        ∀ u≠i, d u≤criticalPhysicalGridValue L false := by
  filter_upwards [criticalPeriodic_top_two_and_projector,criticalPeriodic_topVector_outer] with n ht hp
  dsimp only at ht hp ⊢
  let L := n+2
  let M := criticalComplexPhysicalTransfer L
  let h := criticalComplexPhysicalTransfer_posSemidef L
  let d := h.isHermitian.eigenvalues
  let Λ := criticalPhysicalGridValue L true
  let s := criticalPhysicalGridValue L false
  let R := physicalRotationComplex L
  let v (i : Bits L) : Bits L → ℂ := ⇑(h.isHermitian.eigenvectorBasis i)
  let w (i : Bits L) := Rᴴ.mulVec (v i)
  have hR : Rᴴ*R=1 := physicalRotation_isUnitary L
  have hR' : R*Rᴴ=1 := Matrix.mul_eq_one_comm.mp hR
  have hm (i : Bits L) : M.mulVec (v i)=(d i : ℂ) • v i :=
    h.isHermitian.mulVec_eigenvectorBasis i
  have hw (i j : Bits L) :
      dotProduct (star (w i)) (w j) = if i=j then 1 else 0 := by
    have hz : (Rᴴ)ᴴ*Rᴴ=1 := by rwa [conjTranspose_conjTranspose]
    unfold w
    rw [criticalUnitary_dot_preserve _ hz]
    exact criticalUnitary_basis_dot h.isHermitian i j
  have hne (i : Bits L) : w i≠0 := by
    intro his
    have hx := hw i i
    simp [his] at hx
  have hrot (i : Bits L) :
      (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer L)).mulVec (w i) =
        (d i : ℂ) • w i := by
    rw [physicalRotation_similar]
    change ((Rᴴ*M*R).mulVec (Rᴴ.mulVec (v i))) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,hR',mul_one,
      ← Matrix.mulVec_mulVec,hm,Matrix.mulVec_smul]
  obtain ⟨u,hu,he⟩ := ht.2.1
  obtain ⟨i,hi⟩ := criticalHermitian_find_index h.isHermitian Λ u hu he
  change d i=Λ at hi
  obtain ⟨z,hz,he'⟩ := ht.2.2.1
  obtain ⟨j,hj⟩ := criticalHermitian_find_index h.isHermitian s z hz he'
  change d j=s at hj
  refine ⟨i,j,fun hij => (ne_of_gt ht.1) (hi.symm.trans (hij ▸ hj)),hi,hj,?_⟩
  intro a ha
  have hva : v a≠0 := by
    intro hv
    apply hne a
    simp [w,hv]
  rcases ht.2.2.2.1 (d a) ⟨v a,hva,hm a⟩ with hh | hh
  · have ha' : d a=Λ := Complex.ofReal_injective hh
    have p1 := hp (w i)
      (by simpa only [if_pos rfl] using hw i i)
      (by simpa only [hi] using hrot i)
    have p2 := hp (w a)
      (by simpa only [if_pos rfl] using hw a a)
      (by simpa only [ha'] using hrot a)
    have hp' := congrArg (fun X : Matrix (Bits L) (Bits L) ℂ => X.mulVec (w a))
      (p1.symm.trans p2)
    change (vecMulVec (w i) (fun j => star (w i j))).mulVec (w a) =
      (vecMulVec (w a) (fun j => star (w a j))).mulVec (w a) at hp'
    rw [criticalOuter_mulVec,criticalOuter_mulVec,hw i a,hw a a,if_neg (Ne.symm ha),
      if_pos rfl,zero_smul,one_smul] at hp'
    exact False.elim (hne a hp'.symm)
  · exact hh

end CornerActualScan
end IsingInAField
