import IsingInAField.ConnectedMonomialEnumeration
import IsingInAField.SquareRepresentativeNormalization

namespace IsingInAField

/-- Translating an exponent preserves its total degree. -/
theorem degree_squareMultiIndexTranslate (t : LatticeVertex) (d : LatticeVertex →₀ ℕ) :
    (squareMultiIndexTranslate t d).degree = d.degree := by
  unfold squareMultiIndexTranslate Finsupp.degree
  rw [Finsupp.domCongr_apply]
  exact Finsupp.sum_equivMapDomain (squareTranslate t) d (fun _ m => m)

private theorem manhattanDistance_squareTranslate (t u v : LatticeVertex) :
    manhattanDistance (squareTranslate t u) (squareTranslate t v) = manhattanDistance u v := by
  have hx : u.1 + t.1 - (v.1 + t.1) = u.1 - v.1 := by omega
  have hy : u.2 + t.2 - (v.2 + t.2) = u.2 - v.2 := by omega
  simp [manhattanDistance, squareTranslate, hx, hy]

/-- Translation is a graph isomorphism on the induced nearest-neighbor graphs. -/
def squareRegionGraph_translate_iso (t : LatticeVertex) (S : Finset LatticeVertex) :
    squareRegionGraph S ≃g squareRegionGraph (S.image (squareTranslate t)) where
  toEquiv := (squareTranslate t).subtypeEquiv (fun v => by simp)
  map_rel_iff' := by
    intro u v
    change manhattanDistance (squareTranslate t u.1) (squareTranslate t v.1) = 1 ↔
      manhattanDistance u.1 v.1 = 1
    rw [manhattanDistance_squareTranslate]

theorem connected_squareMultiIndexTranslate_iff (t : LatticeVertex) (d : LatticeVertex →₀ ℕ) :
    (squareRegionGraph (squareMultiIndexTranslate t d).support).Connected ↔
      (squareRegionGraph d.support).Connected := by
  rw [support_squareMultiIndexTranslate]
  exact (squareRegionGraph_translate_iso t d.support).connected_iff.symm

/-- Degree-n connected exponents whose highest-row rightmost site is the origin. -/
noncomputable def anchoredDegreeMonomials (n : ℕ) : Finset (LatticeVertex →₀ ℕ) := by
  classical
  exact (originConnectedDegreeMonomials n).filter fun d =>
    ∃ hd : d.support.Nonempty, squareSupportAnchor d.support hd = 0

theorem mem_anchoredDegreeMonomials {n : ℕ} {d : LatticeVertex →₀ ℕ} :
    d ∈ anchoredDegreeMonomials n ↔
      d.degree = n ∧ (squareRegionGraph d.support).Connected ∧
        ∃ hd : d.support.Nonempty, squareSupportAnchor d.support hd = 0 := by
  classical
  simp only [anchoredDegreeMonomials, Finset.mem_filter, mem_originConnectedDegreeMonomials]
  constructor
  · rintro ⟨⟨hdeg, _, hconn⟩, ha⟩
    exact ⟨hdeg, hconn, ha⟩
  · rintro ⟨hdeg, hconn, hd, ha⟩
    have h0 := squareSupportAnchor_mem d.support hd
    rw [ha] at h0
    exact ⟨⟨hdeg, h0, hconn⟩, hd, ha⟩

theorem squareMultiIndexRepresentative_mem_anchoredDegreeMonomials
    {n : ℕ} {d : LatticeVertex →₀ ℕ} (hd : d.support.Nonempty)
    (hdeg : d.degree = n) (hconn : (squareRegionGraph d.support).Connected) :
    squareMultiIndexRepresentative d hd ∈ anchoredDegreeMonomials n := by
  apply mem_anchoredDegreeMonomials.mpr
  refine ⟨?_, ?_, support_squareMultiIndexTranslate_nonempty _ hd,
    squareMultiIndexRepresentative_anchor d hd⟩
  · simpa only [squareMultiIndexRepresentative, degree_squareMultiIndexTranslate] using hdeg
  · exact (connected_squareMultiIndexTranslate_iff _ _).mpr hconn

/-- Each translation class of connected degree-n exponents has exactly one
member of the finite anchored enumeration. -/
theorem existsUnique_mem_anchoredDegreeMonomials
    {n : ℕ} {d : LatticeVertex →₀ ℕ} (hd : d.support.Nonempty)
    (hdeg : d.degree = n) (hconn : (squareRegionGraph d.support).Connected) :
    ∃! e, e ∈ anchoredDegreeMonomials n ∧ ∃ t, squareMultiIndexTranslate t d = e := by
  let e := squareMultiIndexRepresentative d hd
  refine ⟨e, ⟨squareMultiIndexRepresentative_mem_anchoredDegreeMonomials hd hdeg hconn, _, rfl⟩, ?_⟩
  intro e' he'
  apply (existsUnique_squareMultiIndexRepresentative d hd).unique
  · exact ⟨he'.2, (mem_anchoredDegreeMonomials.mp he'.1).2.2⟩
  · exact ⟨⟨_, rfl⟩, support_squareMultiIndexTranslate_nonempty _ hd,
      squareMultiIndexRepresentative_anchor d hd⟩

end IsingInAField
