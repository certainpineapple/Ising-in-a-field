import IsingInAField.Activity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace IsingInAField

variable {V : Type*} [DecidableEq V]

/-- Edges with both endpoints in the selected vertex set. Loops are counted
once as internal edges and contribute twice to the incidence count. -/
def internalEdges (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

/-- Degree with endpoint incidences counted separately, including loops twice. -/
def vertexDegree (E : Finset (V × V)) (v : V) : ℕ :=
  (E.filter fun e => e.1 = v).card + (E.filter fun e => e.2 = v).card

private theorem endpoint_count (E : Finset (V × V)) (S : Finset V)
    (f : V × V → V) :
    (∑ v ∈ S, (E.filter fun e => f e = v).card) =
      ∑ e ∈ E, if f e ∈ S then 1 else 0 := by
  classical
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Summed incidences in S equal cut incidences plus twice the internal edges. -/
theorem incidence_sum_eq_cut_add_internal (E : Finset (V × V)) (S : Finset V) :
    (∑ v ∈ S, vertexDegree E v) = (cutEdges E S).card + 2 * (internalEdges E S).card := by
  classical
  unfold vertexDegree
  rw [Finset.sum_add_distrib, endpoint_count E S Prod.fst,
    endpoint_count E S Prod.snd, ← Finset.sum_add_distrib]
  unfold cutEdges internalEdges
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [h1, h2]

/-- Four incidences at every vertex of S yield the usual boundary formula. -/
theorem cut_card_eq_four_mul_card_sub (E : Finset (V × V)) (S : Finset V)
    (hdeg : ∀ v ∈ S, vertexDegree E v = 4) :
    (cutEdges E S).card = 4 * S.card - 2 * (internalEdges E S).card := by
  have h := incidence_sum_eq_cut_add_internal E S
  have hs : (∑ v ∈ S, vertexDegree E v) = 4 * S.card := by
    calc
      (∑ v ∈ S, vertexDegree E v) = ∑ v ∈ S, (4 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hdeg v hv
      _ = 4 * S.card := by simp [Nat.mul_comm]
  rw [hs] at h
  omega

/-- With constant edge weight q, the degree-four boundary exponent gives the
second monomial form of the square-lattice activity polynomial. -/
theorem pow_cut_eq_pow_sq {R : Type*} [Monoid R] (E : Finset (V × V))
    (S : Finset V) (q : R)
    (hdeg : ∀ v ∈ S, vertexDegree E v = 4)
    : q ^ (cutEdges E S).card =
      (q ^ 2) ^ (2 * S.card - (internalEdges E S).card) := by
  have hcut := cut_card_eq_four_mul_card_sub E S hdeg
  have hexp : (cutEdges E S).card = 2 * (2 * S.card - (internalEdges E S).card) := by omega
  rw [hexp, pow_mul]

end IsingInAField
