import IsingInAField.CriticalFermionInversionParity

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_occupationFlip_reorder {L : ℕ} (σ : Equiv.Perm (Fin L))
    (j : Fin L) (s : Bits L) :
    criticalReorderedBits σ (criticalOccupationFlip j s) =
      criticalOccupationFlip (σ j) (criticalReorderedBits σ s) := by
  funext i
  change Function.update s j (!s j) (σ.symm i) =
    Function.update (s ∘ σ.symm) (σ j) (!(s ∘ σ.symm) (σ j)) i
  by_cases h : i = σ j
  · subst i
    rw [Equiv.symm_apply_apply,Function.update_self,Function.update_self]
    simp [Function.comp_def]
  · have hh : σ.symm i ≠ j := fun he => h (by rw [← he,Equiv.apply_symm_apply])
    simp [h,hh]

private theorem critical_reorder_sign_flip {L : ℕ} (σ : Equiv.Perm (Fin L)) (j : Fin L) (s : Bits L) :
    (-1 : ℂ)^(criticalOccupiedInversions σ (criticalOccupationFlip j s)) *
        (-1 : ℂ)^(criticalOccupiedBefore j s) =
      (-1 : ℂ)^(criticalOccupiedBefore (σ j) (criticalReorderedBits σ s)) *
        (-1 : ℂ)^(criticalOccupiedInversions σ s) := by
  rw [← pow_add,← pow_add]
  let a := criticalOccupiedInversions σ (criticalOccupationFlip j s)
  let b := criticalOccupiedBefore j s
  let c := criticalOccupiedBefore (σ j) (criticalReorderedBits σ s)
  let d := criticalOccupiedInversions σ s
  have h : (a : ZMod 2) + d = (c : ZMod 2) + b := criticalOccupiedInversions_flip_modTwo σ s j
  have e : ((a+b : ℕ) : ZMod 2) = ((c+d : ℕ) : ZMod 2) := by
    push_cast
    have H : (a : ZMod 2)+d+(d+b : ZMod 2) = (c : ZMod 2)+b+(d+b : ZMod 2) :=
      congrArg (fun z : ZMod 2 => z + (d+b : ZMod 2)) h
    calc
      _ = (a : ZMod 2)+d+(d+b : ZMod 2) := by
        rw [add_assoc,← add_assoc (d : ZMod 2),ZModModule.add_self,zero_add]
      _ = _ := by
        rw [H]
        rw [add_assoc,add_left_comm (b : ZMod 2),
          ZModModule.add_self,add_zero]
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp e
  have he (n : ℕ) : (-1 : ℂ)^n = (-1 : ℂ)^(n%2) := by
    nth_rw 1 [← Nat.mod_add_div n 2]
    rw [pow_add,pow_mul]
    norm_num
  change (-1 : ℂ)^(a+b) = (-1 : ℂ)^(c+d)
  rw [he (a+b),he (c+d),hm]

/-- Signed fermion reordering carries an actual Jordan–Wigner
generator into the generator at its new mode label. -/
theorem criticalFermionicReorder_intertwines {L : ℕ} (σ : Equiv.Perm (Fin L))
    (j : Fin L) (y : Bool) :
    criticalFermionicReorder σ * criticalMajorana (j,y) =
      criticalMajorana (σ j,y) * criticalFermionicReorder σ := by
  classical
  let e := criticalReorderedBits σ
  ext a b
  simp only [Matrix.mul_apply,criticalFermionicReorder,Matrix.of_apply]
  have h₁ : (∑ k : Bits L, (if a = e k then
        (-1 : ℂ)^criticalOccupiedInversions σ k else 0) * criticalMajorana (j,y) k b) =
      (-1 : ℂ)^criticalOccupiedInversions σ (e.symm a) *
        criticalMajorana (j,y) (e.symm a) b := by
    rw [Finset.sum_eq_single (e.symm a)]
    · simp
    · intro k _ hk
      have hne : a ≠ e k := fun he => hk (by rw [he,Equiv.symm_apply_apply])
      simp [hne]
    · simp
  have h₂ : (∑ k : Bits L, criticalMajorana (σ j,y) a k *
        (if k = e b then (-1 : ℂ)^criticalOccupiedInversions σ b else 0)) =
      criticalMajorana (σ j,y) a (e b) * (-1 : ℂ)^criticalOccupiedInversions σ b := by
    simp
  change _ = _ at h₁ h₂
  rw [h₁,h₂,criticalMajorana_occupation_entry,criticalMajorana_occupation_entry]
  have hbit : e b (σ j) = b j := by simp [e,criticalReorderedBits]
  rw [hbit]
  by_cases h : e.symm a = criticalOccupationFlip j b
  · have h₂ : a = criticalOccupationFlip (σ j) (e b) := by
      have hh := congrArg e h
      rw [Equiv.apply_symm_apply,critical_occupationFlip_reorder] at hh
      exact hh
    rw [if_pos h,if_pos h₂,h,← mul_assoc,critical_reorder_sign_flip]
    ring
  · have h₂ : a ≠ criticalOccupationFlip (σ j) (e b) := by
      intro hh
      apply h
      apply e.injective
      rwa [Equiv.apply_symm_apply,critical_occupationFlip_reorder]
    simp [h,h₂]

end CornerActualScan
end IsingInAField
