import IsingInAField.ActivityLogClusters
import IsingInAField.SquarePinning

/-! Pinning, support restriction, and subtraction for the square-lattice logarithm. -/

open scoped BigOperators

namespace IsingInAField

variable {K : Type*} [Field K] [CharZero K]

/-- The normalized plus-boundary polynomial as a series on lattice activities. -/
noncomputable def squareActivitySeries (U : Finset LatticeVertex) (q : K) :
    MvPowerSeries LatticeVertex K :=
  indexedActivitySeries (squareEdges U) Prod.fst Prod.snd (fun _ => q) U

theorem squareActivitySeries_eq_partition (U : Finset LatticeVertex) (q : K) :
    squareActivitySeries U q =
      squareActivityPartition U (MvPowerSeries.C LatticeVertex K q) MvPowerSeries.X := by
  rw [squareActivitySeries, indexedActivitySeries_eq_partition]
  rfl

@[simp] theorem constantCoeff_squareActivitySeries (U : Finset LatticeVertex) (q : K) :
    MvPowerSeries.constantCoeff LatticeVertex K (squareActivitySeries U q) = 1 := by
  simp [squareActivitySeries]

/-- In the plus-boundary activity sum, the contribution of a minus set uses
its size and only its induced bonds. -/
theorem squareActivitySeries_eq_internal_bond_sum (U : Finset LatticeVertex) (q : K) :
    squareActivitySeries U q =
      ∑ S ∈ U.powerset,
        MvPowerSeries.C LatticeVertex K ((q ^ 2) ^
          (2 * S.card - (internalEdges (squareEdges U) S).card)) *
          ∏ v ∈ S, MvPowerSeries.X v := by
  rw [squareActivitySeries_eq_partition, squareActivityPartition_eq_internal_sum]
  simp only [map_pow]

/-- Pinning the complement of W to plus retains the exterior bonds of W. -/
theorem restrictSeries_squareActivitySeries {U W : Finset LatticeVertex}
    (hWU : W ⊆ U) (q : K) :
    restrictSeries W (squareActivitySeries U q) = squareActivitySeries W q := by
  rw [squareActivitySeries, restrictSeries_indexedActivitySeries _ _ _ _ _ _ hWU,
    indexedActivitySeries_eq_partition, squareActivitySeries_eq_partition]
  exact indexedActivityPartition_square_restrict hWU
    (MvPowerSeries.C LatticeVertex K q) MvPowerSeries.X

noncomputable def squareActivityLogSeries (U : Finset LatticeVertex) (q : K) :
    MvPowerSeries LatticeVertex K :=
  formalLog (squareActivitySeries U q)

theorem restrictSeries_squareActivityLogSeries {U W : Finset LatticeVertex}
    (hWU : W ⊆ U) (q : K) :
    restrictSeries W (squareActivityLogSeries U q) = squareActivityLogSeries W q := by
  unfold squareActivityLogSeries
  rw [restrictSeries_formalLog _ _ (by simp), restrictSeries_squareActivitySeries hWU]

/-- For a supported monomial it suffices to retain its support, including its
induced bonds. -/
theorem coeff_squareActivityLog_eq_restrict {U W : Finset LatticeVertex}
    (hWU : W ⊆ U) (q : K) (d : LatticeVertex →₀ ℕ) (hd : d.support ⊆ W) :
    MvPowerSeries.coeff K d (squareActivityLogSeries U q) =
      MvPowerSeries.coeff K d (squareActivityLogSeries W q) := by
  have he := congrArg (MvPowerSeries.coeff K d) (restrictSeries_squareActivityLogSeries hWU q)
  rwa [coeff_restrictSeries, if_pos hd] at he

theorem coeff_squareActivityLog_eq_zero_off (U : Finset LatticeVertex)
    (q : K) (d : LatticeVertex →₀ ℕ) (hd : ¬d.support ⊆ U) :
    MvPowerSeries.coeff K d (squareActivityLogSeries U q) = 0 :=
  coeff_formalLogActivity_eq_zero_off (squareEdges U) Prod.fst Prod.snd (fun _ => q) U d hd

/-- The formal logarithm of the ratio for pinning the sites in A to plus. -/
noncomputable def squareActivityLogRatio (U A : Finset LatticeVertex) (q : K) :
    MvPowerSeries LatticeVertex K :=
  formalLog (squareActivitySeries U q * (squareActivitySeries (U \ A) q)⁻¹)

theorem squareActivityLogRatio_eq_sub (U A : Finset LatticeVertex) (q : K) :
    squareActivityLogRatio U A q =
      squareActivityLogSeries U q - squareActivityLogSeries (U \ A) q :=
  formalLog_mul_inv _ _ (by simp) (by simp)

/-- Subtraction removes every monomial whose support avoids the pinned sites. -/
theorem coeff_squareActivityLogRatio_eq_zero_of_disjoint (U A : Finset LatticeVertex) (q : K)
    (d : LatticeVertex →₀ ℕ) (hdis : Disjoint d.support A) :
    MvPowerSeries.coeff K d (squareActivityLogRatio U A q) = 0 := by
  rw [squareActivityLogRatio_eq_sub, map_sub]
  by_cases hd : d.support ⊆ U
  · have hsub : d.support ⊆ U \ A := fun _ hv =>
      Finset.mem_sdiff.mpr ⟨hd hv, Finset.disjoint_left.mp hdis hv⟩
    rw [coeff_squareActivityLog_eq_restrict Finset.sdiff_subset q d hsub, sub_self]
  · rw [coeff_squareActivityLog_eq_zero_off U q d hd,
      coeff_squareActivityLog_eq_zero_off (U \ A) q d
        (fun h => hd (h.trans Finset.sdiff_subset)), sub_zero]

end IsingInAField
