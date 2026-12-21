import IsingInAField.CriticalPhysicalCutSpectrum
import IsingInAField.CriticalMixedEigenvalueMultiset
import IsingInAField.CriticalRenyiHyperbolic

open Matrix
open scoped BigOperators ComplexOrder

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalCrossRenyi (α s : ℝ) : ℝ :=
  criticalBinaryRenyi α (Real.sqrt (1-s^2))

/-- A zero cross singular value contributes zero Rényi entropy. -/
theorem criticalCrossRenyi_zero {α : ℝ} (ha : 0 < α) : criticalCrossRenyi α 0 = 0 := by
  simp [criticalCrossRenyi,criticalBinaryRenyi,criticalModeOccupation,chainSpin,Fintype.sum_bool,
    Real.zero_rpow ha.ne']

/-- The single-mode function in the cross singular value parameter has
the stated hyperbolic-coordinate expression. -/
theorem criticalCrossRenyi_sech (α x : ℝ) (hx : 0 ≤ x) :
    criticalCrossRenyi α (1/Real.cosh x) =
      (1-α)⁻¹ *
        (Real.log (1+Real.exp (-2*α*x)) - α*Real.log (1+Real.exp (-2*x))) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos _
  have hs : 0 ≤ Real.sinh x := (Real.sinh_nonneg_iff).2 hx
  have he : 1-(1/Real.cosh x)^2 = (Real.tanh x)^2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc.ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  rw [criticalCrossRenyi,he,Real.sqrt_sq (by rw [Real.tanh_eq_sinh_div_cosh]; positivity),
    criticalBinaryRenyi_tanh]

/-- Rényi entropy of the actual reduced density matrix, using the
Hermitian spectrum with its multiplicities. -/
noncomputable def criticalPhysicalCutRenyi {m n : ℕ} (σ : Equiv.Perm (Fin (m+n)))
    (w : Bits (m+n) → ℂ) (α : ℝ) : ℝ :=
  let h := (criticalReducedDensity_posSemidef σ w).isHermitian
  (1-α)⁻¹ * Real.log (∑ j, h.eigenvalues j ^ α)

/-- The physical cut's Rényi entropy is the sum of the mode functions
of its cross singular values, with the finite spectrum taken with
multiplicities. -/
theorem criticalPeriodicCut_finite_renyi :
    ∃ L₀ : ℕ, ∀ (m n : ℕ), L₀ ≤ (m+1)+n →
      ∀ (σ : Equiv.Perm (Fin ((m+1)+n))) (w : Bits ((m+1)+n) → ℂ),
        (∑ j, star (w j)*w j = 1) →
        (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer ((m+1)+n))).mulVec w =
          (criticalPhysicalGridValue ((m+1)+n) true : ℂ) • w →
        ∃ (U : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (s : Fin (m+1) → ℝ),
          U*U.transpose = 1 ∧ (∀ j, 0 ≤ s j ∧ s j ≤ 1) ∧
          U * (criticalReorderedPhaseCross σ * (criticalReorderedPhaseCross σ).transpose) *
            U.transpose = diagonal (fun j => (s j)^2) ∧
          ∀ α : ℝ, criticalPhysicalCutRenyi σ w α = ∑ j, criticalCrossRenyi α (s j) := by
  obtain ⟨L₀,H⟩ := criticalPeriodicCut_finite_spectrum
  refine ⟨L₀,?_⟩
  intro m n hL σ w hw he
  obtain ⟨U,V,v,hU,hV,hv,hD,hC⟩ := H m n hL σ w hw he
  let s (j : Fin (m+1)) := Real.sqrt (1-(v j)^2)
  have hn (j : Fin (m+1)) : 0 ≤ 1-(v j)^2 := by nlinarith [(hv j).1,(hv j).2]
  have hs (j : Fin (m+1)) : (s j)^2 = 1-(v j)^2 := Real.sq_sqrt (hn j)
  have hs' (j : Fin (m+1)) : 0 ≤ s j ∧ s j ≤ 1 :=
    ⟨Real.sqrt_nonneg _,by nlinarith [hs j, sq_nonneg (v j),Real.sqrt_nonneg (1-(v j)^2)]⟩
  refine ⟨U,s,hU,hs',?_,?_⟩
  · simpa only [hs] using hC
  · intro α
    let A := criticalReducedDensity σ w
    let hA := (criticalReducedDensity_posSemidef σ w).isHermitian
    let P := criticalJointProjector U V hU hV
    let p := criticalBinaryOccupationWeight v
    have hA' : A = criticalGaussianMixed U V hU hV v := hD.trans
      (criticalGaussianMixed_spectral_resolution m U V hU hV v).symm
    have hE (a : Bits (m+1)) : A * P a = (p a : ℂ) • P a := by
      rw [hA']
      exact criticalGaussianMixed_eigenprojector U V hU hV v a
    have hm := critical_eigenvalue_multiset_of_projectors A hA p P
      (criticalJointProjector_trace _ _ hU hV)
      (fun a => criticalJointPartial_idempotent _ _ hU hV a _)
      (fun i j hij => criticalJointProjector_mul_eq_zero m U V hU hV hij) hE
    have hpows := congrArg (fun T : Multiset ℝ => (T.map (fun r : ℝ => r^α)).sum) hm
    simp only [Multiset.map_map,Function.comp_def] at hpows
    change (1-α)⁻¹ * Real.log (∑ j, hA.eigenvalues j ^ α) = ∑ j, criticalCrossRenyi α (s j)
    have hpows' : (∑ j, hA.eigenvalues j ^ α) = ∑ j, p j ^ α := hpows
    rw [hpows',criticalBinaryRenyi_factorization v (fun j => (hv j).1.le) (fun j => (hv j).2)]
    apply Finset.sum_congr rfl
    intro j _
    rw [criticalCrossRenyi,hs,show 1-(1-(v j)^2) = (v j)^2 by ring,
      Real.sqrt_sq (hv j).1.le]

end CornerActualScan
end IsingInAField
