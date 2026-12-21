import IsingInAField.SquareLogRadius
import IsingInAField.FormalLogTaylor
import IsingInAField.MultivariateActivity
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.PowerSeries.Basic

open scoped BigOperators

namespace IsingInAField

variable {V K : Type*} [DecidableEq V] [Field K] [CharZero K]

private noncomputable def logTaylorPolynomial (p : MvPolynomial V K) (n : ℕ) :
    MvPolynomial V K :=
  -(∑ k ∈ Finset.range n, ((k + 1 : ℕ) : K)⁻¹ • (1 - p) ^ (k + 1))

omit [DecidableEq V] [CharZero K] in
private theorem coe_logTaylorPolynomial (p : MvPolynomial V K) (n : ℕ) :
    (↑(logTaylorPolynomial p n) : MvPowerSeries V K) = formalLogTaylor (↑p) n := by
  change MvPolynomial.coeToMvPowerSeries.ringHom (logTaylorPolynomial p n) = _
  simp only [logTaylorPolynomial, formalLogTaylor, Algebra.smul_def, map_neg, map_sum,
    map_mul, map_pow, map_sub, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.algebraMap_eq, MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply]
  rfl

omit [DecidableEq V] [CharZero K] in
private theorem logTaylorPolynomial_mem_supported {U : Finset V}
    {p : MvPolynomial V K} (hp : p ∈ MvPolynomial.supported K (↑U : Set V)) (n : ℕ) :
    logTaylorPolynomial p n ∈ MvPolynomial.supported K (↑U : Set V) := by
  exact neg_mem (sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (sub_mem (one_mem _) hp) _) _)

omit [DecidableEq V] [CharZero K] in
private theorem rename_logTaylorPolynomial (p : MvPolynomial V K) (n : ℕ) :
    MvPolynomial.rename (fun _ : V => ()) (logTaylorPolynomial p n) =
      logTaylorPolynomial (MvPolynomial.rename (fun _ : V => ()) p) n := by
  simp [logTaylorPolynomial]

omit [DecidableEq V] in
private theorem mapDomain_unit (d : V →₀ ℕ) :
    d.mapDomain (fun _ : V => ()) = Finsupp.single () d.degree := by
  ext
  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.degree]

omit [CharZero K] in
private theorem coeff_rename_unit (U : Finset V) (p : MvPolynomial V K)
    (hp : p ∈ MvPolynomial.supported K (↑U : Set V)) (n : ℕ) :
    MvPolynomial.coeff (Finsupp.single () n) (MvPolynomial.rename (fun _ : V => ()) p) =
      ∑ d ∈ degreeMonomials U n, MvPolynomial.coeff d p := by
  classical
  have hd {d : V →₀ ℕ} (h : d ∈ p.support) : d.support ⊆ U := by
    intro v hv
    exact (MvPolynomial.mem_supported.mp hp) ((MvPolynomial.mem_vars v).mpr ⟨d, h, hv⟩)
  calc
    _ = ∑ d ∈ p.support, if d.degree = n then MvPolynomial.coeff d p else 0 := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      simp only [map_sum, MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial,
        mapDomain_unit, MvPolynomial.coeff_sum, (Finsupp.single_injective ()).eq_iff]
    _ = ∑ d ∈ p.support ∩ degreeMonomials U n, MvPolynomial.coeff d p := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_inter, mem_degreeMonomials]
      exact ⟨fun h => ⟨h.1, hd h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    _ = _ := Finset.sum_subset Finset.inter_subset_right fun d h hn =>
      by
        exact not_ne_iff.mp (fun hc => hn (Finset.mem_inter.mpr ⟨MvPolynomial.mem_support_iff.mpr hc, h⟩))

private theorem coeff_formalLog_rename_unit (U : Finset V) (p : MvPolynomial V K)
    (hp : p ∈ MvPolynomial.supported K (↑U : Set V))
    (hc : MvPolynomial.constantCoeff p = 1) (n : ℕ) :
    MvPowerSeries.coeff K (Finsupp.single () n)
      (formalLog (↑(MvPolynomial.rename (fun _ : V => ()) p) : MvPowerSeries Unit K)) =
      ∑ d ∈ degreeMonomials U n, MvPowerSeries.coeff K d (formalLog (↑p)) := by
  have hconstant : MvPowerSeries.constantCoeff Unit K
      (↑(MvPolynomial.rename (fun _ : V => ()) p)) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_rename]
    exact hc
  rw [coeff_formalLog_eq_taylor _ hconstant _ n (by simp), ← coe_logTaylorPolynomial,
    MvPolynomial.coeff_coe, ← rename_logTaylorPolynomial,
    coeff_rename_unit U _ (logTaylorPolynomial_mem_supported hp n)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [coeff_formalLog_eq_taylor _ (by simpa only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq] using hc) _ n
    (le_of_eq (mem_degreeMonomials.mp hd).2), ← coe_logTaylorPolynomial, MvPolynomial.coeff_coe]


private noncomputable def squareActivityPolynomial (U : Finset LatticeVertex) (q : K) :
    MvPolynomial LatticeVertex K :=
  multivariateActivityPolynomial (squareEdges U) Prod.fst Prod.snd (fun _ => q) U

omit [CharZero K] in
private theorem squareActivityPolynomial_mem_supported {U W : Finset LatticeVertex}
    (hWU : W ⊆ U) (q : K) :
    squareActivityPolynomial W q ∈ MvPolynomial.supported K (↑U : Set LatticeVertex) := by
  rw [squareActivityPolynomial, multivariateActivityPolynomial_eq_sum]
  apply sum_mem
  intro S hS
  apply mul_mem
  · exact (MvPolynomial.supported K (↑U : Set LatticeVertex)).algebraMap_mem _
  · exact prod_mem fun v hv =>
      MvPolynomial.X_mem_supported.mpr (hWU ((Finset.mem_powerset.mp hS) hv))

private theorem coe_squareActivityPolynomial (U : Finset LatticeVertex) (q : K) :
    (↑(squareActivityPolynomial U q) : MvPowerSeries LatticeVertex K) = squareActivitySeries U q := by
  rw [squareActivityPolynomial, multivariateActivityPolynomial_eq_sum,
    squareActivitySeries_eq_partition, squareActivityPartition]
  change MvPolynomial.coeToMvPowerSeries.ringHom _ = _
  simp only [map_sum, map_mul, map_prod, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_C, MvPolynomial.coe_X, indexedBoundaryWeight_prod_eq_boundaryWeight,
    boundaryWeight]

/-- The square lattice cut polynomial after assigning every site the same
formal activity variable. -/
noncomputable def squareUniformActivitySeries (U : Finset LatticeVertex) (q : K) :
    PowerSeries K :=
  ↑(MvPolynomial.rename (fun _ : LatticeVertex => ()) (squareActivityPolynomial U q))

private theorem constantCoeff_squareActivityPolynomial (U : Finset LatticeVertex) (q : K) :
    MvPolynomial.constantCoeff (squareActivityPolynomial U q) = 1 := by
  rw [MvPolynomial.constantCoeff_eq, ← MvPolynomial.coeff_coe, coe_squareActivityPolynomial,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_squareActivitySeries]

theorem constantCoeff_squareUniformActivitySeries (U : Finset LatticeVertex) (q : K) :
    MvPowerSeries.constantCoeff Unit K (squareUniformActivitySeries U q) = 1 := by
  rw [squareUniformActivitySeries, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_rename,
    constantCoeff_squareActivityPolynomial]

/-- Uniform substitution agrees with collecting multivariate logarithmic
coefficients by total degree. -/
theorem squareUniformLogRatioCoeff_eq_powerSeries_coeff
    (U A : Finset LatticeVertex) (q : K) (n : ℕ) :
    squareUniformLogRatioCoeff U A q n =
      PowerSeries.coeff K n (formalLog
        (squareUniformActivitySeries U q * (squareUniformActivitySeries (U \ A) q)⁻¹)) := by
  rw [formalLog_mul_inv _ _ (constantCoeff_squareUniformActivitySeries U q)
    (constantCoeff_squareUniformActivitySeries (U \ A) q), map_sub]
  unfold squareUniformActivitySeries PowerSeries.coeff
  rw [coeff_formalLog_rename_unit U _ (squareActivityPolynomial_mem_supported (Finset.Subset.refl U) q)
      (constantCoeff_squareActivityPolynomial U q),
    coeff_formalLog_rename_unit U _ (squareActivityPolynomial_mem_supported Finset.sdiff_subset q)
      (constantCoeff_squareActivityPolynomial (U \ A) q),
    coe_squareActivityPolynomial, coe_squareActivityPolynomial]
  unfold squareUniformLogRatioCoeff
  simp only [squareActivityLogRatio_eq_sub, map_sub, Finset.sum_sub_distrib, squareActivityLogSeries]

/-- Spatial locality stated for the coefficient in the univariate formal
logarithm of the activity ratio. -/
theorem coeff_squareUniformActivityLog_eq_latticeNeighborhood
    (U A : Finset LatticeVertex) (q : K) (n : ℕ) :
    PowerSeries.coeff K n (formalLog
      (squareUniformActivitySeries U q * (squareUniformActivitySeries (U \ A) q)⁻¹)) =
      PowerSeries.coeff K n (formalLog
        (squareUniformActivitySeries (latticeNeighborhood U A (n - 1)) q *
          (squareUniformActivitySeries (latticeNeighborhood U A (n - 1) \ A) q)⁻¹)) := by
  rw [← squareUniformLogRatioCoeff_eq_powerSeries_coeff,
    ← squareUniformLogRatioCoeff_eq_powerSeries_coeff,
    squareUniformLogRatioCoeff_eq_latticeNeighborhood]
end IsingInAField
