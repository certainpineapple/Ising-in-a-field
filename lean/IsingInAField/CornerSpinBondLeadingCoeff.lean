import IsingInAField.CornerConstantScanCoefficient
import IsingInAField.CornerConstantScanWeight
import IsingInAField.CornerStepBondDeterminant
import IsingInAField.CornerUpdateCounts

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The actual site and bond product for a spin that is constant along
each layer. Site factors may include fixed exterior bonds. -/
noncomputable def cornerLayerSpinWeight (site : V N → Bool → K) (q : K) (s : Bits N) : K :=
  let σ (v : V N) := s ⟨cornerGridLayer (finiteCornerVal v),max_lt v.1.isLt v.2.isLt⟩
  (∏ v : V N, site v (σ v)) *
    ∏ e ∈ CornerPhysical.edges N, cornerSpinBond q (σ e.1) (σ e.2)

/-- Exact physical corner leading coefficient, with the weights for
inter-layer bonds still expressed on the actual finite graph. -/
theorem coeff_cornerMatrix_minimum_spinBond (hN : 0 < N)
    (site : V N → Bool → K) (q : K) (hq : q ≠ 0)
    (S : ScanFamily N n) (hS : IsMinimumCornerFamily N (cornerFamilyOfBits S.embedding)) :
    coeff (cornerFamilyExponent S)
      (cornerExteriorMatrix (n := n) (cornerMatrix hN site (fun _ _ => cornerSpinBond q)) S S) =
      ∏ s : n, cornerLayerSpinWeight site q (S.embedding s) *
        ∏ i : Fin N, if S.embedding s i then (1-q^2)^(cornerLayerWidth i.val-1) else 1 := by
  classical
  obtain ⟨m,p,h₀,h₁,hs,hp,hmono,hcover⟩ := exists_cornerFiniteScan_complete N hN
  rw [coeff_cornerMatrix_eq_constantPhysicalScan hN p h₀ h₁ hp hs hmono hcover _ _ S hS]
  choose j hj hfix hdet using fun t : Fin m => det_physicalScanStep_eval_spinBond (n := n) (hs t) site q hq
  let init (s : n) := eval (fun _ => 1)
    (physicalScanInitial site (fun _ _ => cornerSpinBond q) (S.embedding s))
  let diag (t : Fin m) (s : n) := eval (fun _ => 1)
    (physicalScanStep (p t.castSucc) (p t.succ) site (fun _ _ => cornerSpinBond q)
      (S.embedding s) (S.embedding s))
  let D (s : n) (i : Fin N) := if S.embedding s i then 1-q^2 else 1
  have hUpdates (s : n) : (∏ t : Fin m, D s (j t)) =
      ∏ i : Fin N, if S.embedding s i then (1-q^2)^(cornerLayerWidth i.val-1) else 1 := by
    rw [← Finset.prod_fiberwise' Finset.univ j (D s)]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_const,card_cornerScan_updates p h₀ h₁ j hj hfix i]
    by_cases hb : S.embedding s i = true <;> simp [D,hb]
  have hFull (s : n) : init s * (∏ t : Fin m, diag t s) =
      cornerLayerSpinWeight site q (S.embedding s) :=
    physicalScan_constantBitString_weight p h₀ h₁ hp hs site (fun _ _ => cornerSpinBond q) (S.embedding s)
  simp_rw [hdet _ S hS.downwardClosed]
  change (∏ s : n, init s) * (∏ t : Fin m, ∏ s : n, diag t s * D s (j t)) = _
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib, ← mul_assoc, hFull, hUpdates]

end CornerActualScan
end IsingInAField
