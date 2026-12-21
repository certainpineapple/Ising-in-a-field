import IsingInAField.SquarePathDistance
import IsingInAField.FiniteDiagonalMonomials
import Mathlib.Data.Int.Interval

namespace IsingInAField

/-- The lattice box whose two coordinates lie between -r and r. -/
def centeredLatticeBox (r : ℕ) : Finset LatticeVertex :=
  let side := Finset.Icc (-(r : ℤ)) (r : ℤ)
  side ×ˢ side

private theorem support_card_le_degree (d : LatticeVertex →₀ ℕ) :
    d.support.card ≤ d.degree := by
  calc
    d.support.card = ∑ _v ∈ d.support, (1 : ℕ) := by simp
    _ ≤ d.degree :=
      Finset.sum_le_sum fun _ hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)

/-- An origin-containing connected monomial lies within distance degree minus
one of the origin. The shortest path stays inside its support. -/
theorem manhattanDistance_le_degree_sub_one_of_origin_support_connected
    {d : LatticeVertex →₀ ℕ} (h0 : (0, 0) ∈ d.support)
    (hc : (squareRegionGraph d.support).Connected) {v : LatticeVertex}
    (hv : v ∈ d.support) :
    manhattanDistance v (0, 0) ≤ d.degree - 1 :=
  (manhattanDistance_le_card_sub_one_of_reachable d.support
    (hc ⟨v, hv⟩ ⟨(0, 0), h0⟩)).trans (Nat.sub_le_sub_right (support_card_le_degree d) 1)

/-- The finite coordinate box contains the support of each such monomial. -/
theorem support_subset_centeredLatticeBox_of_origin_support_connected
    {d : LatticeVertex →₀ ℕ} (h0 : (0, 0) ∈ d.support)
    (hc : (squareRegionGraph d.support).Connected) :
    d.support ⊆ centeredLatticeBox (d.degree - 1) := by
  intro v hv
  have hd := manhattanDistance_le_degree_sub_one_of_origin_support_connected h0 hc hv
  simp only [manhattanDistance, Prod.fst, Prod.snd, sub_zero] at hd
  rw [centeredLatticeBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hx : (v.1.natAbs : ℤ) ≤ ((d.degree - 1 : ℕ) : ℤ) := by
    exact_mod_cast (show v.1.natAbs ≤ d.degree - 1 by omega)
  have hy : (v.2.natAbs : ℤ) ≤ ((d.degree - 1 : ℕ) : ℤ) := by
    exact_mod_cast (show v.2.natAbs ≤ d.degree - 1 by omega)
  have hxneg : -v.1 ≤ (v.1.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (show -v.1 ≤ ((-v.1).natAbs : ℤ) from Int.le_natAbs)
  have hyneg : -v.2 ≤ (v.2.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (show -v.2 ≤ ((-v.2).natAbs : ℤ) from Int.le_natAbs)
  exact ⟨⟨by omega, Int.le_natAbs.trans hx⟩, ⟨by omega, Int.le_natAbs.trans hy⟩⟩

/-- Enumerate the degree-n monomials whose support is connected and contains
the origin. These include the representative obtained by putting a chosen
site of each connected support at the origin. -/
noncomputable def originConnectedDegreeMonomials (n : ℕ) : Finset (LatticeVertex →₀ ℕ) := by
  classical
  exact (degreeMonomials (centeredLatticeBox (n - 1)) n).filter fun d =>
    (0, 0) ∈ d.support ∧ (squareRegionGraph d.support).Connected

theorem mem_originConnectedDegreeMonomials {n : ℕ} {d : LatticeVertex →₀ ℕ} :
    d ∈ originConnectedDegreeMonomials n ↔
      d.degree = n ∧ (0, 0) ∈ d.support ∧ (squareRegionGraph d.support).Connected := by
  classical
  simp only [originConnectedDegreeMonomials, Finset.mem_filter, mem_degreeMonomials]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · rintro ⟨hdeg, h0, hc⟩
    subst n
    exact ⟨⟨support_subset_centeredLatticeBox_of_origin_support_connected h0 hc, rfl⟩, h0, hc⟩

end IsingInAField
