import IsingInAField.CriticalFoldingAllPrefixFold
import IsingInAField.CriticalFoldingAllPrefixTruncation
import IsingInAField.CriticalFoldingPhysicalTail
import IsingInAField.CriticalFoldingRotationRank
import IsingInAField.CriticalFoldingRayleigh
import IsingInAField.CriticalFoldingPhysicalPressure

open Matrix Filter
open scoped BigOperators InnerProductSpace Topology ComplexOrder
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_norm_sq_as_mass {I : Type*} [Fintype I]
    (w : EuclideanSpace ℂ I) : ‖w‖^2=∑ a, Complex.normSq (w a) := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl (fun a _ => Complex.sq_norm _)

private theorem criticalFolding_dot_as_mass {I : Type*} [Fintype I] (w : I→ℂ) :
    dotProduct (star w) w=(↑(∑ a, Complex.normSq (w a)) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact Complex.normSq_eq_conj_mul_self.symm

private theorem criticalFolding_inner_as_dot {I : Type*} [Fintype I]
    (w v : EuclideanSpace ℂ I) :
    ⟪w,v⟫_ℂ=dotProduct (star (fun a => w a)) (fun a => v a) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

/-- The actual positive transfer sandwich, constructed from the
normalized top state and the uniformly bounded original-prefix tails. -/
theorem criticalFolding_actual_sandwich {α ε b : ℝ}
    (hα : 0<α) (hα₁ : α<1) (hε : 0<ε) (hb : 0<b)
    (hslack : (2+((1-α)/α)*((1+1/α)/12+ε))*b < (1-α)/α) :
    let τ (D : ℕ) := Real.exp (((1-α)/α) *
      (((1+1/α)/12+ε)*Real.log (criticalOverlapSelectedWidth 2 b D : ℝ)-Real.log (D : ℝ)))
    ∀ᶠ D : ℕ in atTop,
      let n := criticalFoldingArc b D
      let k := 2*n
      let q := Real.exp (-2*criticalSquareCoupling)
      (1-2*(k : ℝ)*τ D)*
        criticalPeriodicTopEigenvalue (k+k) criticalSquareCoupling criticalSquareCoupling_pos ≤
      criticalTrialFD D q^k * criticalPeriodicTopEigenvalue k criticalSquareCoupling criticalSquareCoupling_pos := by
  classical
  dsimp only
  let n := criticalFoldingArc b
  let L (D : ℕ) := n D+(2*n D)+n D
  let τ (D : ℕ) := Real.exp (((1-α)/α) *
    (((1+1/α)/12+ε)*Real.log (criticalOverlapSelectedWidth 2 b D : ℝ)-Real.log (D : ℝ)))
  have hwidth (D : ℕ) : criticalOverlapSelectedWidth 2 b D=L D := by
    norm_num [criticalOverlapSelectedWidth,L,n,criticalFoldingArc] <;> omega
  have hn := criticalFoldingArc_tendsto hb
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun D => show n D≤n D+2*n D+n D by omega) hn
  have hLs : Tendsto (fun D => L D-2) atTop atTop := (tendsto_sub_atTop_nat 2).comp hL
  obtain ⟨L₀,hTail⟩ := criticalFolding_uniform_original_tail hα hα₁ hε
  have hτ : Tendsto (fun D => (criticalOverlapSelectedWidth 2 b D : ℝ)^2*τ D) atTop (𝓝 0) :=
     criticalFolding_scaled_tail_zero τ hb (div_pos (sub_pos.mpr hα₁) hα) hslack
       (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
       (Filter.Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hn.eventually (eventually_ge_atTop (1 : ℕ)),
    hL.eventually (eventually_ge_atTop L₀),
    hLs.eventually criticalPhysicalTopIndex_eventually,
    hLs.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually,
    hτ.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop (1 : ℕ)] with D hnD hL₀ hTop hGrid hSmall hD
  change 1 ≤ n D at hnD
  have hL2 : 2≤L D := by dsimp [L]; omega
  have hsz : L D-2+2=L D := Nat.sub_add_cancel hL2
  dsimp only at hTop hGrid
  rw [hsz] at hTop hGrid
  let M := criticalComplexPhysicalTransfer (L D)
  let H := criticalComplexPhysicalTransfer_posSemidef (L D)
  let R := physicalRotationComplex (L D)
  have hR : Rᴴ*R=1 := physicalRotation_isUnitary _
  have hR' : R*Rᴴ=1 := Matrix.mul_eq_one_comm.mp hR
  obtain ⟨i,j,_,hi,_,_⟩ := hTop
  let w : Bits (L D)→ℂ := ⇑(H.isHermitian.eigenvectorBasis i)
  let v : EuclideanSpace ℂ (Bits (L D)) := (Rᴴ).mulVec w
  have hw : dotProduct (star w) w=1 := by
    simpa only [w,if_pos rfl] using criticalUnitary_basis_dot H.isHermitian i i
  have hv : dotProduct (star (fun a => v a)) (fun a => v a)=1 := by
    change dotProduct (star (Rᴴ.mulVec w)) (Rᴴ.mulVec w)=1
    rw [criticalUnitary_dot_preserve _ (by simpa only [Matrix.conjTranspose_conjTranspose] using hR')]
    exact hw
  have hvM : (∑ a, Complex.normSq (v a))=1 := by
    rw [criticalFolding_dot_as_mass] at hv
    exact Complex.ofReal_injective (hv.trans Complex.ofReal_one.symm)
  have hvN : ‖v‖=1 := by
    have hsq := criticalFolding_norm_sq_as_mass v
    rw [hvM] at hsq
    nlinarith [norm_nonneg v]
  have he : (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (L D))).mulVec
      (fun a => v a) = (criticalPhysicalGridValue (L D) true : ℂ) • (fun a => v a) := by
    have hW := H.isHermitian.mulVec_eigenvectorBasis i
    rw [hi] at hW
    rw [physicalRotation_similar]
    change (Rᴴ*M*R).mulVec (Rᴴ.mulVec w)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hR',Matrix.mul_one,
      ← Matrix.mulVec_mulVec,hW,Matrix.mulVec_smul]
    rfl
  have ht : (L D : ℝ)*τ D<1 := by
    rw [hwidth] at hSmall
    have hpos : (1:ℝ)≤(L D:ℝ) := by exact_mod_cast (show 1≤L D by omega)
    exact (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le).trans_lt hSmall
  have hA : ∀ k (hk : k≤L D), ∃ T : Matrix (Bits k) (Bits (L D-k)) ℂ, T.rank≤D ∧
      (∑ a,∑ b,Complex.normSq ((criticalFoldingCutAt (fun a => v a) k hk - T) a b)) ≤ τ D := by
    intro k hk
    simpa only [τ,hwidth] using hTail hL₀ (show 0<D by omega) (fun a => v a) hvM he k hk
  obtain ⟨v',hv',hRank,hov⟩ := criticalFolding_allPrefix_truncation
    (show 0<D by omega) v hvN (τ D) ht hA
  let φ := R.mulVec (fun a => v' a)
  have hφ : (∑ a,Complex.normSq (φ a))=1 := by
    have hmass := criticalFolding_norm_sq_as_mass v'
    rw [hv',one_pow] at hmass
    have hunit := criticalUnitary_dot_preserve R hR (fun a => v' a) (fun a => v' a)
    rw [criticalFolding_dot_as_mass,criticalFolding_dot_as_mass,← hmass,Complex.ofReal_one] at hunit
    exact Complex.ofReal_injective (hunit.trans Complex.ofReal_one.symm)
  have hφRank (k) (hk : k≤L D) : (criticalFoldingCutAt φ k hk).rank≤D :=
    (criticalFolding_rotation_rank_le (fun a => v' a) k hk).trans (hRank k hk)
  have hUpper := criticalFolding_allPrefix_bound (m:=n D) (k:=2*n D)
    (show 0<n D by omega) (show 0<D by omega) φ hφ hφRank
  have hLower := criticalFolding_rayleigh_lower H φ i
  have hRV : R.mulVec (fun a => v a)=w := by
    change R.mulVec (Rᴴ.mulVec w)=w
    rw [Matrix.mulVec_mulVec,hR',Matrix.one_mulVec]
  have hProd := criticalUnitary_dot_preserve R hR (fun a => v a) (fun a => v' a)
  change dotProduct (star (R.mulVec (fun a => v a))) φ = _ at hProd
  rw [hRV] at hProd
  rw [criticalFolding_inner_as_dot,Complex.sq_norm,← hProd] at hov
  have hled := mul_le_mul_of_nonneg_right hov (H.eigenvalues_nonneg i)
  rw [hi,← hGrid] at hLower hled
  have hres := (hled.trans (by simpa only [w, mul_comm] using hLower)).trans hUpper
  have hlen : L D=(2*n D)+(2*n D) := by dsimp [L]; omega
  have hhalf : n D+n D=2*n D := by omega
  rw [hhalf] at hres
  simp only [hlen,Nat.cast_add] at hres
  convert hres using 2 <;> ring

end CornerActualScan
end IsingInAField
