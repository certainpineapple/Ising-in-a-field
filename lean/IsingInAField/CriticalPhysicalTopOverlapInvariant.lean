import IsingInAField.CriticalTrialManuscriptOverlap

open Matrix Filter
open scoped Topology ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- The original physical leading state can be rephased freely.
Transport both vectors and the probe into the Majorana coordinates;
the verified rank-one projector there forces equal squared overlaps. -/
theorem criticalPhysicalTopOverlap_invariant_eventually :
    ∀ᶠ n : ℕ in atTop,
      let L := n+2
      let Λ := criticalPhysicalGridValue L true
      let T := criticalComplexPhysicalTransfer L
      ∀ v w ψ : Bits L → ℂ,
        (∑ i, star (v i)*v i=1) → (∑ i, star (w i)*w i=1) →
        T.mulVec v=(Λ : ℂ) • v → T.mulVec w=(Λ : ℂ) • w →
          Complex.normSq (∑ i, star (v i)*ψ i) = Complex.normSq (∑ i, star (w i)*ψ i) := by
  filter_upwards [criticalPeriodic_topVector_outer] with n hp
  dsimp only at hp ⊢
  intro v w ψ hv hw hTv hTw
  let L := n+2
  let R := physicalRotationComplex L
  have hR : Rᴴ*R=1 := physicalRotation_isUnitary L
  have hR' : R*Rᴴ=1 := Matrix.mul_eq_one_comm.mp hR
  have hRU : (Rᴴ)ᴴ*Rᴴ=1 := by rwa [conjTranspose_conjTranspose]
  have hrot_norm (u : Bits L → ℂ) (hu : ∑ i, star (u i)*u i=1) :
      (∑ i, star ((Rᴴ.mulVec u) i)*(Rᴴ.mulVec u) i)=1 := by
    change dotProduct (star (Rᴴ.mulVec u)) (Rᴴ.mulVec u)=1
    rw [criticalUnitary_dot_preserve _ hRU]
    exact hu
  have hrot_eig (u : Bits L → ℂ)
      (hu : (criticalComplexPhysicalTransfer L).mulVec u=(criticalPhysicalGridValue L true : ℂ) • u) :
      (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer L)).mulVec (Rᴴ.mulVec u) =
        (criticalPhysicalGridValue L true : ℂ) • Rᴴ.mulVec u := by
    rw [physicalRotation_similar]
    change ((Rᴴ * criticalComplexPhysicalTransfer L * R).mulVec (Rᴴ.mulVec u)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,hR',mul_one,
      ← Matrix.mulVec_mulVec,hu,Matrix.mulVec_smul]
  have p1 := hp (Rᴴ.mulVec v) (hrot_norm v hv) (hrot_eig v hTv)
  have p2 := hp (Rᴴ.mulVec w) (hrot_norm w hw) (hrot_eig w hTw)
  have houter := criticalSquaredOverlap_eq_of_outer (Rᴴ.mulVec v) (Rᴴ.mulVec w) (Rᴴ.mulVec ψ)
    (p1.symm.trans p2)
  change Complex.normSq (dotProduct (star v) ψ) = Complex.normSq (dotProduct (star w) ψ)
  change Complex.normSq (dotProduct (star (Rᴴ.mulVec v)) (Rᴴ.mulVec ψ)) =
    Complex.normSq (dotProduct (star (Rᴴ.mulVec w)) (Rᴴ.mulVec ψ)) at houter
  simpa only [criticalUnitary_dot_preserve _ hRU] using houter

/-- The L238 bound is independent of which unit top vector is used
in the original, unrotated physical basis. -/
theorem criticalTrial_manuscript_overlap_anyLeading (D : ℕ) [NeZero D] :
    let q := Real.exp (-2*criticalSquareCoupling)
    let F := criticalTrialFD D q
    let g := criticalBulkSpectralPressure
    let δ := g-Real.log F
    ∃ A : Bool → Matrix (Fin D) (Fin D) ℂ,
      criticalTrialE_singularNorm A=1 ∧ criticalLargestSingular (criticalTrialB q A)=F ∧
      ∀ᶠ k : ℕ in atTop,
        let L := 2*(k+1)
        let Λ := criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos
        let second := criticalPhysicalGridValue L false
        let f := Real.log Λ-(L : ℝ)*g
        let Δ := Real.log (Λ/second)
        ∀ w : Bits L → ℂ,
          (∑ i, star (w i)*w i=1) →
          (criticalComplexPhysicalTransfer L).mulVec w=(Λ : ℂ) • w →
          ∀ j : ℕ,
            Real.exp (-(j : ℝ)*((L : ℝ)*δ+f))-(D : ℝ)^2*Real.exp (-(j : ℝ)*Δ) ≤
              Complex.normSq (∑ i, star (w i)*criticalAlternatingTrial A (k+1) i) := by
  obtain ⟨A,hA,hB,h⟩ := criticalTrial_manuscript_overlap D
  refine ⟨A,hA,hB,?_⟩
  have hk : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k≤2*k; omega) tendsto_id
  filter_upwards [h,hk.eventually criticalPhysicalTopOverlap_invariant_eventually,
    hk.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually] with k hcl hinv htop
  dsimp only at hcl hinv htop ⊢
  obtain ⟨v,hv,hTv,hbound⟩ := hcl
  intro w hw hTw j
  have heq := hinv v w (criticalAlternatingTrial A (k+1)) hv hw
    (by rw [← htop]; exact hTv) (by rw [← htop]; exact hTw)
  exact (hbound j).trans_eq heq

end CornerActualScan
end IsingInAField
