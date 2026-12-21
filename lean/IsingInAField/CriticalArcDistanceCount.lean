import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card



namespace IsingInAField
namespace CornerActualScan

/-- The sites immediately before a change of arc membership. -/
def criticalArcBoundary {L : ℕ} [NeZero L] (cut : Fin L → Bool) : Finset (Fin L) :=
  Finset.univ.filter (fun i => cut i ≠ cut (i+1))

/-- Along a directed circular segment whose endpoints have different
memberships, one of its first d edges crosses an arc boundary. -/
private theorem criticalArc_boundary_on_segment {L : ℕ} [NeZero L]
    (cut : Fin L → Bool) (i : Fin L) (d : ℕ)
    (h : cut i ≠ cut (i+(d : Fin L))) :
    ∃ j : Fin d, i+(j.val : Fin L) ∈ criticalArcBoundary cut := by
  induction d with
  | zero => simp at h
  | succ d ih =>
    by_cases hh : cut i = cut (i+(d : Fin L))
    · refine ⟨Fin.last d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      rw [Fin.val_last,add_assoc,← Nat.cast_succ]
      rwa [← hh]
    · obtain ⟨j,hj⟩ := ih hh
      exact ⟨j.castSucc,hj⟩

/-- At most d times the number of interfaces have unlike endpoints at
a directed distance d. The bound is independent of the arc lengths. -/
theorem criticalArc_directed_distance_count {L : ℕ} [NeZero L]
    (cut : Fin L → Bool) (d : ℕ) :
    (Finset.univ.filter (fun i : Fin L => cut i ≠ cut (i+(d : Fin L)))).card ≤
      (criticalArcBoundary cut).card*d := by
  classical
  let S := Finset.univ.filter (fun i : Fin L => cut i ≠ cut (i+(d : Fin L)))
  let B := criticalArcBoundary cut
  have H (i : S) : ∃ j : Fin d, i.val+(j.val : Fin L) ∈ B :=
    criticalArc_boundary_on_segment cut i.val d (Finset.mem_filter.mp i.property).2
  let j (i : S) : Fin d := Classical.choose (H i)
  let f (i : S) : B × Fin d := ⟨⟨i.val+(j i).val,Classical.choose_spec (H i)⟩,j i⟩
  have hf : Function.Injective f := by
    intro i k h
    have hj : j i = j k := congrArg Prod.snd h
    have he : i.val+((j i).val : Fin L) = k.val+((j k).val : Fin L) :=
      congrArg (Subtype.val ∘ Prod.fst) h
    rw [hj] at he
    exact Subtype.ext (add_right_cancel he)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using hc

end CornerActualScan
end IsingInAField
