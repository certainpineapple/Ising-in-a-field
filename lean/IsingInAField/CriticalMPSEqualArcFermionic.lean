import IsingInAField.CriticalMPSEqualArcRank
import IsingInAField.CriticalCyclicCutSchmidtRank

open Matrix
namespace IsingInAField
namespace CornerActualScan

private theorem criticalMPS_lt_of_arc_lt {u v n i j : ℕ} (hu : u < v) (hi : i < n) :
    u*n+i < v*n+j := by
  calc
    _ < (u+1)*n := by rw [Nat.add_mul,Nat.one_mul]; omega
    _ ≤ v*n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.le_add_right _ _

private theorem criticalMPS_arc_lt_of_lt {u v n i j : ℕ} (hj : j < n)
    (h : u*n+i < v*n+j) : u ≤ v := by
  by_contra! hn
  exact (not_lt_of_ge (criticalMPS_lt_of_arc_lt (i:=j) (j:=i) hn hj).le) h

private theorem criticalMPS_same_side_order {m n} (a b : Fin m × Fin n) (ε : ℕ)
    (h : a.1.val*n+a.2.val < b.1.val*n+b.2.val) :
    (2*a.1.val+ε)*n+a.2.val < (2*b.1.val+ε)*n+b.2.val := by
  have h' := criticalMPS_arc_lt_of_lt b.2.isLt h
  rcases lt_or_eq_of_le h' with hh | hh
  · exact criticalMPS_lt_of_arc_lt (by omega) a.2.isLt
  · rw [hh] at h ⊢
    omega

/-- The canonical equal-arc ordering preserves the order within each side. -/
theorem criticalEqualArc_stable (m n : ℕ) :
    criticalStableCut (criticalEqualArcOldOrder m n).symm := by
  classical
  intro i j hij hs
  let τ := criticalEqualArcOldOrder m n
  let p : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  have he (a b : Fin (m*n)) (h : a < b) :
      τ (Fin.castAdd (m*n) a) < τ (Fin.castAdd (m*n) b) := by
    obtain ⟨u,rfl⟩ := p.surjective a
    obtain ⟨v,rfl⟩ := p.surjective b
    change u.2.val+n*u.1.val < v.2.val+n*v.1.val at h
    have hh : u.1.val*n+u.2.val < v.1.val*n+v.2.val := by
      simpa only [Nat.mul_comm n,Nat.add_comm u.2.val,Nat.add_comm v.2.val] using h
    change (τ (Fin.castAdd _ (p u))).val < (τ (Fin.castAdd _ (p v))).val
    dsimp only [τ,p]
    rw [criticalEqualArcOldOrder_even m n u.1 u.2,criticalEqualArcOldOrder_even m n v.1 v.2]
    exact criticalMPS_same_side_order u v 0 hh
  have ho (a b : Fin (m*n)) (h : a < b) :
      τ (Fin.natAdd (m*n) a) < τ (Fin.natAdd (m*n) b) := by
    obtain ⟨u,rfl⟩ := p.surjective a
    obtain ⟨v,rfl⟩ := p.surjective b
    change u.2.val+n*u.1.val < v.2.val+n*v.1.val at h
    have hh : u.1.val*n+u.2.val < v.1.val*n+v.2.val := by
      simpa only [Nat.mul_comm n,Nat.add_comm u.2.val,Nat.add_comm v.2.val] using h
    change (τ (Fin.natAdd _ (p u))).val < (τ (Fin.natAdd _ (p v))).val
    dsimp only [τ,p]
    rw [criticalEqualArcOldOrder_odd m n u.1 u.2,criticalEqualArcOldOrder_odd m n v.1 v.2]
    exact criticalMPS_same_side_order u v 1 hh
  apply lt_of_not_ge
  intro hn
  have hh : τ.symm j < τ.symm i := lt_of_le_of_ne hn (fun e =>
    (ne_of_lt hij) (τ.symm.injective e.symm))
  let a := τ.symm j
  let b := τ.symm i
  have HAB : (a.val < m*n ↔ b.val < m*n) := hs.symm
  have H : τ a < τ b := by
    refine Fin.addCases (motive := fun a =>
      a < b → (a.val < m*n ↔ b.val < m*n) → τ a < τ b)
      (fun u => ?_) (fun u => ?_) a hh HAB
    · refine Fin.addCases (motive := fun b =>
        Fin.castAdd (m*n) u < b → ((Fin.castAdd (m*n) u).val < m*n ↔ b.val < m*n) →
          τ (Fin.castAdd (m*n) u) < τ b) (fun v => ?_) (fun v => ?_) b
      · exact fun hv _ => he u v (by simpa using hv)
      · exact fun _ hb => False.elim ((not_lt_of_ge (Nat.le_add_right _ _))
          (hb.mp (by simpa using u.isLt)))
    · refine Fin.addCases (motive := fun b =>
        Fin.natAdd (m*n) u < b → ((Fin.natAdd (m*n) u).val < m*n ↔ b.val < m*n) →
          τ (Fin.natAdd (m*n) u) < τ b) (fun v => ?_) (fun v => ?_) b
      · exact fun _ hb => False.elim ((not_lt_of_ge (Nat.le_add_right _ _))
          (hb.mpr (by simpa using v.isLt)))
      · exact fun hv _ => ho u v (by simpa using hv)
  exact (not_lt_of_ge hij.le) (by simpa [a,b] using H)

/-- Actual canonical cut after signed fermion reordering: at most one
binary sector per complementary arc on top of the 2m D-valued bonds. -/
theorem criticalSiteProductTrial_equalArc_fermionic_rank {m n D : ℕ} (hm : 0 < m)
    (U : Fin (m*n+m*n) → Bool → Matrix (Fin D) (Fin D) ℂ) :
    (criticalCutCoefficients (m*n) (m*n)
      ((criticalFermionicReorder (criticalEqualArcOldOrder m n).symm).mulVec
        (criticalSiteProductTrial U))).rank ≤ 2^m * D^(m+m) := by
  let p : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  let label (i : Fin (m*n)) := (p.symm i).1
  let good (i : Fin (m*n)) (u : Fin m) := decide (u < label i)
  refine (criticalStableCut_rank_column_arcs _ (criticalEqualArc_stable m n)
    (criticalSiteProductTrial U) label good ?_).trans ?_
  · intro i j
    obtain ⟨u,rfl⟩ := p.surjective i
    obtain ⟨v,rfl⟩ := p.surjective j
    simp only [good,label,Equiv.symm_apply_apply,decide_eq_true_eq,Equiv.symm_symm]
    change (criticalEqualArcOldOrder m n (Fin.natAdd _ (p v))).val <
      (criticalEqualArcOldOrder m n (Fin.castAdd _ (p u))).val ↔ v.1.val < u.1.val
    dsimp only [p]
    rw [criticalEqualArcOldOrder_odd m n v.1 v.2,criticalEqualArcOldOrder_even m n u.1 u.2]
    constructor
    · intro h
      have := criticalMPS_arc_lt_of_lt u.2.isLt h
      omega
    · intro h
      exact criticalMPS_lt_of_arc_lt (u:=2*v.1.val+1) (v:=2*u.1.val) (by omega) v.2.isLt
  · exact Nat.mul_le_mul_left _ (criticalSiteProductTrial_equalArc_rank hm U)

end CornerActualScan
end IsingInAField
