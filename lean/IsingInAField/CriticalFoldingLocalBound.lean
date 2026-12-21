import IsingInAField.CriticalFoldingBalancedNorm
import IsingInAField.CriticalFoldingRectangularPad
import IsingInAField.CriticalTrialOptimizer

open Matrix
open scoped Matrix.L2OpNorm BigOperators
namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalFoldingPencil {I J : Type*}
    (q : ℝ) (s : Bool) (A : Bool → Matrix I J ℂ) : Matrix I J ℂ :=
  ∑ b : Bool, (criticalLocalColumn q s b : ℂ) • A b

/-- Rectangular middle transfer, retaining the horizontal bit at both ends. -/
noncomputable def criticalFoldingB {I J : Type*}
    (q : ℝ) (A : Bool → Matrix I J ℂ) : Matrix (Bool×(I×I)) (Bool×(J×J)) ℂ :=
  Matrix.of fun x y => ∑ s : Bool,
    ((criticalLocalColumn q s x.1 * criticalLocalColumn q s y.1 : ℝ) : ℂ) *
      criticalFoldingPencil q s A x.2.1 y.2.1 * star (criticalFoldingPencil q s A x.2.2 y.2.2)

private theorem criticalFoldingProd_not_range {I J K L : Type*}
    (e : I ↪ J) (f : K ↪ L) (a : J×L) (ha : a ∉ Set.range (e.prodMap f)) :
    a.1 ∉ Set.range e ∨ a.2 ∉ Set.range f := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨j,hj⟩ := h.2
  exact ha ⟨(i,j),Prod.ext hi hj⟩

theorem criticalFoldingE_padding {I J I' J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J']
    (e : I↪I') (f : J↪J') (A : Bool → Matrix I J ℂ) :
    criticalFoldingE (fun b => criticalPadRect e f (A b)) =
      criticalPadRect (e.prodMap e) (f.prodMap f) (criticalFoldingE A) := by
  apply criticalPadRect_eq_of_entries
  · intro i j
    simp only [criticalFoldingE,Matrix.of_apply,Function.Embedding.coe_prodMap,
      Prod.map_fst,Prod.map_snd,criticalPadRect_on]
  · intro a b ha
    obtain h | h := criticalFoldingProd_not_range e e a ha
    · simp [criticalFoldingE,criticalPadRect_left_off _ _ _ h]
    · simp [criticalFoldingE,criticalPadRect_left_off _ _ _ h]
  · intro a b hb
    obtain h | h := criticalFoldingProd_not_range f f b hb
    · simp [criticalFoldingE,criticalPadRect_right_off _ _ _ _ h]
    · simp [criticalFoldingE,criticalPadRect_right_off _ _ _ _ h]

private theorem criticalFoldingPencil_padding {I J I' J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J']
    (e : I↪I') (f : J↪J') (A : Bool → Matrix I J ℂ) (q : ℝ) (s : Bool) :
    criticalFoldingPencil q s (fun b => criticalPadRect e f (A b)) =
      criticalPadRect e f (criticalFoldingPencil q s A) := by
  simp only [criticalFoldingPencil,criticalPadRect,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul]

theorem criticalFoldingB_padding {I J I' J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J']
    (e : I↪I') (f : J↪J') (A : Bool → Matrix I J ℂ) (q : ℝ) :
    criticalFoldingB q (fun b => criticalPadRect e f (A b)) =
      criticalPadRect ((Function.Embedding.refl Bool).prodMap (e.prodMap e))
        ((Function.Embedding.refl Bool).prodMap (f.prodMap f)) (criticalFoldingB q A) := by
  let E := (Function.Embedding.refl Bool).prodMap (e.prodMap e)
  let F := (Function.Embedding.refl Bool).prodMap (f.prodMap f)
  change _ = criticalPadRect E F _
  apply criticalPadRect_eq_of_entries
  · intro i j
    simp only [criticalFoldingB,Matrix.of_apply,criticalFoldingPencil_padding,E,F,
      Function.Embedding.coe_prodMap,Prod.map_fst,Prod.map_snd,Function.Embedding.refl_apply,
      criticalPadRect_on]
  · intro a b ha
    have hr : a.2 ∉ Set.range (e.prodMap e) := by
      intro hab
      obtain ⟨u,hu⟩ := hab
      exact ha ⟨(a.1,u),Prod.ext rfl hu⟩
    obtain h | h := criticalFoldingProd_not_range e e a.2 hr
    · simp [criticalFoldingB,criticalFoldingPencil_padding,criticalPadRect_left_off _ _ _ h]
    · simp [criticalFoldingB,criticalFoldingPencil_padding,criticalPadRect_left_off _ _ _ h]
  · intro a b hb
    have hr : b.2 ∉ Set.range (f.prodMap f) := by
      intro hab
      obtain ⟨u,hu⟩ := hab
      exact hb ⟨(b.1,u),Prod.ext rfl hu⟩
    obtain h | h := criticalFoldingProd_not_range f f b.2 hr
    · simp [criticalFoldingB,criticalFoldingPencil_padding,criticalPadRect_right_off _ _ _ _ h]
    · simp [criticalFoldingB,criticalFoldingPencil_padding,criticalPadRect_right_off _ _ _ _ h]

/-- Local double-layer contraction in the original spin basis.
The horizontal indices have not been contracted or identified. -/
theorem criticalFoldingB_eq_spin_slice {I J : Type*} (q : ℝ)
    (A : Bool → Matrix I J ℂ) (x : Bool×(I×I)) (y : Bool×(J×J)) :
    criticalFoldingB q A x y =
      ∑ a : Bool, ∑ b : Bool, (criticalLocalSlice q a b x.1 y.1 : ℂ) *
        A a x.2.1 y.2.1 * star (A b x.2.2 y.2.2) := by
  simp only [criticalFoldingB,criticalFoldingPencil,criticalLocalSlice,Matrix.of_apply,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,star_sum,StarMul.star_mul,Complex.star_def,
    Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  simp only [Fintype.sum_bool]
  ring

/-- Original local B bound for arbitrary positive rectangular bond sizes,
proved by exact zero padding into the manuscript's square optimum. -/
theorem criticalFolding_balanced_B_bound {l r D : ℕ}
    [NeZero l] [NeZero r] [NeZero D] (hL : l≤D) (hR : r≤D)
    (A : Bool → Matrix (Fin l) (Fin r) ℂ) (d : Fin r → ℝ) (e : Fin l → ℝ)
    (hd : ∀ i, 0<d i)
    (hF : criticalFoldingKraus A (diagonal fun i => (d i : ℂ)) = diagonal fun i => (e i : ℂ))
    (hK : criticalFoldingKraus (fun a => (A a)ᴴ) (diagonal fun i => (e i : ℂ)) =
      diagonal fun i => (d i : ℂ)) (q : ℝ) :
    ‖criticalFoldingB q A‖ ≤ criticalTrialFD D q := by
  let u : Fin l↪Fin D := Fin.castLEEmb hL
  let v : Fin r↪Fin D := Fin.castLEEmb hR
  let p (a : Bool) := criticalPadRect u v (A a)
  have hn : ‖criticalFoldingE A‖=1 := criticalFolding_balanced_E_norm A d e hd hF hK
  obtain ⟨_,_,_,hmax⟩ := criticalTrialFD_attained (D:=D) q
  have hh := hmax p
  change ‖criticalFoldingB q p‖/‖criticalFoldingE p‖ ≤ _ at hh
  dsimp only [p] at hh
  rw [criticalFoldingB_padding,criticalFoldingE_padding,criticalPadRect_norm,
    criticalPadRect_norm,hn,div_one] at hh
  exact hh

end CornerActualScan
end IsingInAField
