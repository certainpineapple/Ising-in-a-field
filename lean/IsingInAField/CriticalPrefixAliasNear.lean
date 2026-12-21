import IsingInAField.CriticalPrefixFarAlias

open Matrix Complex

namespace IsingInAField
namespace CornerActualScan

/-- The two nearest alias kernels in prefix coordinates. -/
noncomputable def criticalPrefixAliasNearRight (m n p : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (criticalInterfaceHilbert m n i.rev j)^p

noncomputable def criticalPrefixAliasNearLeft (m n p : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (criticalInterfaceHilbert m n i j.rev)^p

theorem criticalPrefixAliasProfile_entry {m n : ℕ} (a : ℂ) (p : ℕ)
    (i : Fin m) (j : Fin n) :
    (a*criticalPhaseAliasProfile (m+n : ℕ) ((m+n : ℕ)-criticalPrefixDirectedDistance i j) p).re =
      (a.re*Real.pi^p)*criticalPrefixAliasNearLeft m n p i j -
      (a.re*(-Real.pi)^p)*criticalPrefixAliasNearRight m n p i j +
      criticalPrefixFarAlias m n p a i j := by
  let L := m+n
  let r := criticalPrefixDirectedDistance i j
  let u : ℝ := i.val+j.rev.val+1
  let v : ℝ := i.rev.val+j.val+1
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hπ := Real.pi_pos
  obtain ⟨h₀,h₁⟩ := criticalPrefixDirectedDistance_endpoints i j
  change r = _ at h₀
  change (L : ℤ)-r = _ at h₁
  have hU : (((L : ℤ)-r : ℤ) : ℂ) = (u : ℂ) := by rw [h₁]; simp [u]
  have hV : ((((L : ℤ)-r-(L : ℤ) : ℤ)) : ℂ) = (-v : ℝ) := by
    rw [show (L : ℤ)-r-(L : ℤ)=-r by ring,h₀]
    push_cast
    simp [v]
  have hFar : ((u : ℂ)/(L : ℂ)) = (((n : ℝ)+i.val-j.val)/((m : ℝ)+n) : ℝ) := by
    norm_cast
    have hj : ((j.rev.val : ℝ)+j.val+1)=n := by
      exact_mod_cast (show j.rev.val+j.val+1=n by rw [Fin.val_rev]; have := j.isLt; omega)
    unfold u L
    push_cast
    congr 1
    linarith
  change (a*criticalPhaseAliasProfile (L : ℕ) ((L : ℤ)-r) p).re = _
  unfold criticalPhaseAliasProfile criticalPrefixAliasNearLeft criticalPrefixAliasNearRight
    criticalPrefixFarAlias criticalInterfaceHilbert
  rw [mul_add,mul_sub]
  simp only [Matrix.of_apply,hU,hV,Complex.add_re,Complex.sub_re]
  have huS : (a*((u : ℂ)⁻¹)^p).re = a.re*u⁻¹^p := by
    rw [← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hvS : (a*(((-v : ℝ) : ℂ)⁻¹)^p).re = a.re*(-v)⁻¹^p := by
    rw [← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [huS,hvS]
  have heu : Real.pi^p*(1/(Real.pi*u))^p = u⁻¹^p := by
    rw [← mul_pow]
    congr 1
    field_simp [hπ.ne',hu.ne']
  have hev : (-Real.pi)^p*(1/(Real.pi*v))^p = (-v)⁻¹^p := by
    rw [← mul_pow]
    congr 1
    field_simp [hπ.ne',hv.ne']
  change _ = (a.re*Real.pi^p)*(1/(Real.pi*u))^p -
      (a.re*(-Real.pi)^p)*(1/(Real.pi*v))^p + _
  rw [mul_assoc (a.re),mul_assoc (a.re),heu,hev]
  congr 1
  have hLC : (((L : ℤ) : ℂ)) = (((m : ℝ)+n : ℝ) : ℂ) := by unfold L; push_cast; rfl
  have hf₀ : (u : ℂ)/((L : ℤ) : ℂ) =
      (((n : ℝ)+i.val-j.val)/((m : ℝ)+n) : ℝ) := by simpa using hFar
  rw [hf₀,hLC]
  rw [← Complex.ofReal_inv,← Complex.ofReal_pow,
    show ∀ z w : ℂ, a*(z*w)=z*(a*w) from fun z w => by ring,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,inv_pow,one_div]

end CornerActualScan
end IsingInAField
