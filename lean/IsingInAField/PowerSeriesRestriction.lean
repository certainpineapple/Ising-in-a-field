import Mathlib.RingTheory.MvPowerSeries.Basic

/-! Setting all variables outside a given finite set to zero in a formal series. -/

open scoped BigOperators

namespace IsingInAField

variable {V R : Type*} [DecidableEq V] [CommSemiring R]

omit [DecidableEq V] in
private theorem support_add_subset_iff (a b : V →₀ ℕ) (S : Finset V) :
    (a + b).support ⊆ S ↔ a.support ⊆ S ∧ b.support ⊆ S := by
  constructor
  · intro h
    constructor
    · intro v hv
      apply h
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      have ha := Finsupp.mem_support_iff.mp hv
      omega
    · intro v hv
      apply h
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      have hb := Finsupp.mem_support_iff.mp hv
      omega
  · rintro ⟨ha, hb⟩ v hv
    by_cases hz : a v = 0
    · apply hb
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, hz, zero_add] at hv
      exact Finsupp.mem_support_iff.mpr hv
    · exact ha (Finsupp.mem_support_iff.mpr hz)

/-- Keep exactly the monomials whose support stays in S. -/
noncomputable def restrictSeries (S : Finset V) :
    MvPowerSeries V R →+* MvPowerSeries V R where
  toFun f := fun d => if d.support ⊆ S then MvPowerSeries.coeff R d f else 0
  map_zero' := by
    apply MvPowerSeries.ext
    intro d
    change (if d.support ⊆ S then MvPowerSeries.coeff R d 0 else 0) =
      MvPowerSeries.coeff R d 0
    simp
  map_one' := by
    apply MvPowerSeries.ext
    intro d
    change (if d.support ⊆ S then MvPowerSeries.coeff R d 1 else 0) =
      MvPowerSeries.coeff R d 1
    by_cases hd : d = 0
    · subst d
      simp
    · simp [MvPowerSeries.coeff_one, hd]
  map_add' f g := by
    apply MvPowerSeries.ext
    intro d
    change (if d.support ⊆ S then MvPowerSeries.coeff R d (f + g) else 0) =
      (if d.support ⊆ S then MvPowerSeries.coeff R d f else 0) +
      (if d.support ⊆ S then MvPowerSeries.coeff R d g else 0)
    by_cases h : d.support ⊆ S <;> simp [h]
  map_mul' f g := by
    apply MvPowerSeries.ext
    intro d
    change (if d.support ⊆ S then MvPowerSeries.coeff R d (f * g) else 0) =
      MvPowerSeries.coeff R d ((show MvPowerSeries V R from fun a =>
        if a.support ⊆ S then MvPowerSeries.coeff R a f else 0) * (show MvPowerSeries V R from fun b =>
        if b.support ⊆ S then MvPowerSeries.coeff R b g else 0))
    have hcoeff (F G : MvPowerSeries V R) :
        MvPowerSeries.coeff R d (F * G) =
          ∑ p ∈ Finset.antidiagonal d,
            MvPowerSeries.coeff R p.1 F * MvPowerSeries.coeff R p.2 G :=
      MvPowerSeries.coeff_mul d F G
    rw [hcoeff f g, hcoeff _ _]
    by_cases hd : d.support ⊆ S
    · rw [if_pos hd]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hadd := Finset.mem_antidiagonal.mp hp
      have hSupport := (support_add_subset_iff p.1 p.2 S).mp (hadd.symm ▸ hd)
      simp [MvPowerSeries.coeff_apply, hSupport.1, hSupport.2]
    · rw [if_neg hd]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases h₁ : p.1.support ⊆ S
      · have h₂ : ¬p.2.support ⊆ S := fun h =>
          hd (hadd ▸ (support_add_subset_iff p.1 p.2 S).mpr ⟨h₁, h⟩)
        simp [MvPowerSeries.coeff_apply, h₂]
      · simp [MvPowerSeries.coeff_apply, h₁]

theorem coeff_restrictSeries (S : Finset V) (d : V →₀ ℕ) (f : MvPowerSeries V R) :
    MvPowerSeries.coeff R d (restrictSeries S f) =
      if d.support ⊆ S then MvPowerSeries.coeff R d f else 0 := rfl

@[simp] theorem constantCoeff_restrictSeries (S : Finset V) (f : MvPowerSeries V R) :
    MvPowerSeries.constantCoeff V R (restrictSeries S f) = MvPowerSeries.constantCoeff V R f := by
  change MvPowerSeries.coeff R (0 : V →₀ ℕ) (restrictSeries S f) =
    MvPowerSeries.coeff R (0 : V →₀ ℕ) f
  simp [coeff_restrictSeries]

theorem restrictSeries_X (S : Finset V) (v : V) :
    restrictSeries S (MvPowerSeries.X v : MvPowerSeries V R) =
      if v ∈ S then MvPowerSeries.X v else 0 := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_restrictSeries]
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    by_cases hd : d = Finsupp.single v 1
    · subst d
      simp [Finsupp.support_single_ne_zero, hv]
    · simp [MvPowerSeries.coeff_X, hd]
  · rw [if_neg hv]
    by_cases hd : d = Finsupp.single v 1
    · subst d
      simp [Finsupp.support_single_ne_zero, hv]
    · simp [MvPowerSeries.coeff_X, hd]

@[simp] theorem restrictSeries_C (S : Finset V) (a : R) :
    restrictSeries S (MvPowerSeries.C V R a) = MvPowerSeries.C V R a := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_restrictSeries]
  by_cases hd : d = 0
  · subst d
    simp
  · simp [MvPowerSeries.coeff_C, hd]

end IsingInAField
