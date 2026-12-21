import IsingInAField.SquareTranslationRepresentative

namespace IsingInAField

/-- Move every site multiplicity by the same translation. -/
def squareMultiIndexTranslate (t : LatticeVertex) (d : LatticeVertex →₀ ℕ) :
    LatticeVertex →₀ ℕ :=
  Finsupp.domCongr (squareTranslate t) d

theorem support_squareMultiIndexTranslate (t : LatticeVertex) (d : LatticeVertex →₀ ℕ) :
    (squareMultiIndexTranslate t d).support = d.support.image (squareTranslate t) :=
  Finset.map_eq_image _ _

theorem support_squareMultiIndexTranslate_nonempty (t : LatticeVertex) {d : LatticeVertex →₀ ℕ}
    (hd : d.support.Nonempty) : (squareMultiIndexTranslate t d).support.Nonempty := by
  rw [support_squareMultiIndexTranslate]
  exact hd.image _

private theorem squareMultiIndexTranslate_add (s t : LatticeVertex) (d : LatticeVertex →₀ ℕ) :
    squareMultiIndexTranslate t (squareMultiIndexTranslate s d) =
      squareMultiIndexTranslate (s + t) d := by
  have h : (squareTranslate s).trans (squareTranslate t) = squareTranslate (s + t) := by
    apply Equiv.ext
    intro v
    change (v.1 + s.1 + t.1, v.2 + s.2 + t.2) =
      (v.1 + (s.1 + t.1), v.2 + (s.2 + t.2))
    exact Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  simp only [squareMultiIndexTranslate, Finsupp.domCongr_apply,
    ← Finsupp.equivMapDomain_trans, h]

private theorem squareMultiIndexTranslate_zero (d : LatticeVertex →₀ ℕ) :
    squareMultiIndexTranslate 0 d = d := by
  ext v
  change d (v.1 - 0, v.2 - 0) = d v
  simp

theorem squareSupportAnchor_multiIndexTranslate (t : LatticeVertex)
    {d : LatticeVertex →₀ ℕ} (hd : d.support.Nonempty) :
    squareSupportAnchor (squareMultiIndexTranslate t d).support
        (support_squareMultiIndexTranslate_nonempty t hd) =
      squareTranslate t (squareSupportAnchor d.support hd) := by
  simpa only [← support_squareMultiIndexTranslate t d] using
    squareSupportAnchor_translate d.support hd t

/-- Move the rightmost occupied point in the highest row to the origin. -/
def squareMultiIndexRepresentative (d : LatticeVertex →₀ ℕ) (hd : d.support.Nonempty) :
    LatticeVertex →₀ ℕ :=
  squareMultiIndexTranslate (-squareSupportAnchor d.support hd) d

theorem squareMultiIndexRepresentative_anchor (d : LatticeVertex →₀ ℕ)
    (hd : d.support.Nonempty) :
    squareSupportAnchor (squareMultiIndexRepresentative d hd).support
      (support_squareMultiIndexTranslate_nonempty _ hd) = 0 := by
  unfold squareMultiIndexRepresentative
  rw [squareSupportAnchor_multiIndexTranslate]
  exact Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)

theorem squareMultiIndexRepresentative_translate (t : LatticeVertex)
    (d : LatticeVertex →₀ ℕ) (hd : d.support.Nonempty) :
    squareMultiIndexRepresentative (squareMultiIndexTranslate t d)
        (support_squareMultiIndexTranslate_nonempty t hd) =
      squareMultiIndexRepresentative d hd := by
  unfold squareMultiIndexRepresentative
  rw [squareSupportAnchor_multiIndexTranslate, squareMultiIndexTranslate_add]
  congr 1
  let a := squareSupportAnchor d.support hd
  change t + -(a + t) = -a
  abel

/-- Two nonempty multivariate exponents have the same anchored representative
exactly when one translates to the other. -/
theorem squareMultiIndexRepresentative_eq_iff
    (d e : LatticeVertex →₀ ℕ) (hd : d.support.Nonempty) (he : e.support.Nonempty) :
    squareMultiIndexRepresentative d hd = squareMultiIndexRepresentative e he ↔
      ∃ t, squareMultiIndexTranslate t d = e := by
  constructor
  · intro h
    let a := squareSupportAnchor d.support hd
    let b := squareSupportAnchor e.support he
    refine ⟨-a + b, ?_⟩
    change squareMultiIndexTranslate (-a) d = squareMultiIndexTranslate (-b) e at h
    rw [← squareMultiIndexTranslate_add, h, squareMultiIndexTranslate_add, neg_add_cancel,
      squareMultiIndexTranslate_zero]
  · rintro ⟨t, rfl⟩
    exact (squareMultiIndexRepresentative_translate t d hd).symm


/-- The unique translate whose highest-row rightmost occupied point is the origin. -/
theorem existsUnique_squareMultiIndexRepresentative (d : LatticeVertex →₀ ℕ)
    (hd : d.support.Nonempty) :
    ∃! e : LatticeVertex →₀ ℕ, (∃ t, squareMultiIndexTranslate t d = e) ∧
      ∃ he : e.support.Nonempty, squareSupportAnchor e.support he = 0 := by
  refine ⟨squareMultiIndexRepresentative d hd,
    ⟨⟨_, rfl⟩, ⟨support_squareMultiIndexTranslate_nonempty _ hd,
      squareMultiIndexRepresentative_anchor d hd⟩⟩, ?_⟩
  rintro e ⟨⟨t, rfl⟩, he, hanchor⟩
  have hr := squareMultiIndexRepresentative_translate t d hd
  unfold squareMultiIndexRepresentative at hr
  rw [hanchor, neg_zero, squareMultiIndexTranslate_zero] at hr
  exact hr
end IsingInAField
