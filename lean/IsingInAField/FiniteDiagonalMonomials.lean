import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finset.Powerset

namespace IsingInAField

variable {V : Type*} [DecidableEq V]

private noncomputable def encodeDegreeMonomial (U : Finset V) (n : ℕ)
    (f : ↥U → Fin (n + 1)) : V →₀ ℕ :=
  Finsupp.onFinset U (fun v => if h : v ∈ U then (f ⟨v, h⟩).val else 0) (by
    intro v hv
    by_contra hn
    exact hv (dif_neg hn))

/-- Exponents of total degree `n` supported inside the finite set `U`. -/
noncomputable def degreeMonomials (U : Finset V) (n : ℕ) : Finset (V →₀ ℕ) := by
  classical
  exact (((Finset.univ : Finset (↥U → Fin (n + 1))).image fun f =>
    encodeDegreeMonomial U n f).filter fun d => d.degree = n)

/-- Membership is exactly the support and total-degree condition. -/
theorem mem_degreeMonomials {U : Finset V} {n : ℕ} {d : V →₀ ℕ} :
    d ∈ degreeMonomials U n ↔ d.support ⊆ U ∧ d.degree = n := by
  classical
  constructor
  · intro hd
    simp only [degreeMonomials, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and] at hd
    obtain ⟨f, hf⟩ := hd.1
    subst d
    constructor
    · intro v hv
      by_contra hn
      have hv' : encodeDegreeMonomial U n f v ≠ 0 := Finsupp.mem_support_iff.mp hv
      rw [encodeDegreeMonomial, Finsupp.onFinset_apply, dif_neg hn] at hv'
      exact hv' rfl
    · exact hd.2
  · rintro ⟨hSupport, hDegree⟩
    simp only [degreeMonomials, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    let f : ↥U → Fin (n + 1) := fun v => ⟨d v, by
      have hle : d v ≤ d.degree := by
        by_cases hv : v.1 ∈ d.support
        · exact Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) hv
        · have hzero := Finsupp.not_mem_support_iff.mp hv
          simp [hzero]
      rw [hDegree] at hle
      exact Nat.lt_succ_of_le hle⟩
    refine ⟨⟨f, ?_⟩, hDegree⟩
    ext v
    by_cases hv : v ∈ U
    · rw [encodeDegreeMonomial, Finsupp.onFinset_apply, dif_pos hv]
    · have hz : d v = 0 := by
        by_contra hne
        exact hv (hSupport (Finsupp.mem_support_iff.mpr hne))
      rw [encodeDegreeMonomial, Finsupp.onFinset_apply, dif_neg hv]
      exact hz.symm

end IsingInAField
