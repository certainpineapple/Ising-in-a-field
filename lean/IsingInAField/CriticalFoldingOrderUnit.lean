import IsingInAField.CriticalTrialOperatorNorm
import Mathlib.Order.Filter.AtTopBot.Basic

open Matrix Filter
open scoped BigOperators ComplexOrder Topology
namespace IsingInAField
namespace CornerActualScan

/-- A positive diagonal matrix is an order unit for finite Hermitian
matrices. This is the exact domination used in the balanced gauge. -/
theorem criticalFolding_diagonal_order_unit {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (X : Matrix I I ℂ) (hX : X.IsHermitian) :
    ∃ t : ℝ, 0≤t ∧ ((t : ℂ) • diagonal (fun i => (d i : ℂ))-X).PosSemidef := by
  classical
  let U : Matrix I I ℂ := hX.eigenvectorUnitary
  let p := hX.eigenvalues
  let M := max 0 (Finset.univ.sup' Finset.univ_nonempty p)
  let r := Finset.univ.inf' Finset.univ_nonempty d
  have hM : 0≤M := le_max_left _ _
  have hp (i) : p i ≤ M := (Finset.le_sup' p (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  have hr : 0<r := by change 0 < Finset.univ.inf' _ d; rw [hj]; exact hd j
  have hr' (i) : r≤d i := Finset.inf'_le d (Finset.mem_univ i)
  let t := M/r
  have ht : 0≤t := div_nonneg hM hr.le
  refine ⟨t,ht,?_⟩
  have hleft : ((t : ℂ) • diagonal (fun i => (d i : ℂ)) - (M : ℂ) • (1 : Matrix I I ℂ)).PosSemidef := by
    rw [← diagonal_one,← diagonal_smul,← diagonal_smul,diagonal_sub]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    change (0 : ℂ) ≤ (t : ℂ)*(d i : ℂ) - (M : ℂ)*1
    rw [mul_one,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.zero_le_real]
    have hh := mul_le_mul_of_nonneg_left (hr' i) ht
    have hh' : t*r=M := div_mul_cancel₀ _ hr.ne'
    rw [hh'] at hh
    exact sub_nonneg.mpr hh
  have hright : ((M : ℂ) • (1 : Matrix I I ℂ)-X).PosSemidef := by
    have hU : U*Uᴴ=1 := by
      simpa only [U,Matrix.star_eq_conjTranspose] using unitary.coe_mul_star_self hX.eigenvectorUnitary
    have hD : X=U*diagonal (fun i => (p i : ℂ))*Uᴴ := hX.spectral_theorem
    have hM' : (M : ℂ) • (1 : Matrix I I ℂ) =
        U * diagonal (fun _ => (M : ℂ)) * Uᴴ := by
      rw [show (fun _ : I => (M : ℂ)) = (M : ℂ) • (fun _ : I => (1 : ℂ)) by ext i; simp,
        diagonal_smul,diagonal_one,Matrix.mul_smul,Matrix.smul_mul,mul_one,hU]
    rw [hM',hD,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    change (0 : ℂ) ≤ (M : ℂ)-(p i : ℂ)
    rw [← Complex.ofReal_sub,Complex.zero_le_real]
    exact sub_nonneg.mpr (hp i)
  have h := hleft.add hright
  rwa [sub_add_sub_cancel] at h

/-- Positive iteration fixing the order unit cannot expand a Hermitian
eigenmatrix which has a strictly positive quadratic expectation. -/
theorem criticalFolding_positive_fixed_no_expansion {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (d : I → ℝ) (hd : ∀ i, 0<d i)
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hF : ∀ X, X.PosSemidef → (F X).PosSemidef)
    (hS : F (diagonal fun i => (d i : ℂ)) = diagonal fun i => (d i : ℂ))
    (X : Matrix I I ℂ) (hX : X.IsHermitian) (v : I → ℂ)
    (hv : 0 < (dotProduct (star v) (X.mulVec v)).re)
    (r : ℝ) (hE : F X=(r : ℂ) • X) : r≤1 := by
  by_contra! hr
  let S := diagonal (fun i => (d i : ℂ))
  obtain ⟨t,ht,hdom⟩ := criticalFolding_diagonal_order_unit d hd X hX
  have hloop (n : ℕ) : ((t : ℂ) • S - ((r^n : ℝ) : ℂ) • X).PosSemidef := by
    induction n with
    | zero => simpa [S] using hdom
    | succ n ih =>
      have hh := hF _ ih
      rw [map_sub,map_smul,map_smul,show F S=S from hS,hE,smul_smul,← Complex.ofReal_mul,← pow_succ] at hh
      exact hh
  let a := (dotProduct (star v) (X.mulVec v)).re
  let b := t*(dotProduct (star v) (S.mulVec v)).re
  have hb (n : ℕ) : r^n*a≤b := by
    have hh := (hloop n).re_dotProduct_nonneg v
    change 0 ≤ (dotProduct (star v) ((((t : ℂ) • S)-((r^n : ℝ) : ℂ) • X).mulVec v)).re at hh
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,dotProduct_sub,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hh
    exact sub_nonneg.mp hh
  have hpow : Tendsto (fun n : ℕ => r^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨n,hn⟩ := (eventually_atTop.mp (hpow.eventually (eventually_ge_atTop (b/a+1))))
  have hh := hn n le_rfl
  have hlarge : b < r^n*a := by
    apply (div_lt_iff₀ hv).mp
    change b/a < r^n
    linarith
  exact (not_lt_of_ge (hb n)) hlarge

end CornerActualScan
end IsingInAField
