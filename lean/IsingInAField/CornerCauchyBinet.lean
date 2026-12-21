import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

open Matrix
open scoped BigOperators

namespace IsingInAField

/-- An exterior basis index is a family of k distinct strings. -/
abbrev CornerExteriorFamily (τ n : Type*) [Fintype n] :=
  {S : Finset τ // S.card = Fintype.card n}

noncomputable def CornerExteriorFamily.enumeration
    {τ n : Type*} [Fintype n] [DecidableEq τ] (F : CornerExteriorFamily τ n) :
    n ≃ F.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, F.property])

noncomputable def CornerExteriorFamily.embedding
    {τ n : Type*} [Fintype n] [DecidableEq τ] (F : CornerExteriorFamily τ n) :
    n ↪ τ :=
  F.enumeration.toEmbedding.trans (Function.Embedding.subtype _)

private theorem map_univ_familyEmbedding
    {τ n : Type*} [Fintype n] [DecidableEq τ] (F : CornerExteriorFamily τ n) :
    Finset.univ.map F.embedding = F.val := by
  ext i
  constructor
  · rintro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    exact (F.enumeration j).property
  · intro hi
    exact Finset.mem_map.mpr ⟨F.enumeration.symm ⟨i,hi⟩, Finset.mem_univ _, by
      change (F.enumeration (F.enumeration.symm ⟨i,hi⟩)).val = i
      simp⟩

private noncomputable def familyPermEmbedding
    {τ n : Type*} [Fintype n] [DecidableEq τ] (p : CornerExteriorFamily τ n × Equiv.Perm n) :
    n ↪ τ :=
  p.2.toEmbedding.trans p.1.embedding

private theorem familyPermEmbedding_image
    {τ n : Type*} [Fintype n] [DecidableEq τ] (p : CornerExteriorFamily τ n × Equiv.Perm n) :
    Finset.univ.map (familyPermEmbedding p) = p.1.val := by
  rw [familyPermEmbedding, ← Finset.map_map, Finset.univ_map_embedding, map_univ_familyEmbedding]

private noncomputable def familyPermEquiv
    (τ n : Type*) [Fintype n] [DecidableEq τ] :
    (CornerExteriorFamily τ n × Equiv.Perm n) ≃ (n ↪ τ) := by
  classical
  refine Equiv.ofBijective familyPermEmbedding ⟨?_,?_⟩
  · rintro ⟨F,σ⟩ ⟨G,π⟩ h
    have he : F = G := Subtype.ext (by
      rw [← familyPermEmbedding_image (F,σ), ← familyPermEmbedding_image (G,π), h])
    subst G
    congr 1
    ext i
    exact F.embedding.injective (congrArg (fun g : n ↪ τ => g i) h)
  · intro p
    let F : CornerExteriorFamily τ n := ⟨Finset.univ.map p, by simp⟩
    let g : n → F.val := fun i => ⟨p i, Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j hij
        exact p.injective (congrArg Subtype.val hij)
      · intro i
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp i.property
        exact ⟨j,Subtype.ext hj⟩
    let σ : Equiv.Perm n := (Equiv.ofBijective g hg).trans F.enumeration.symm
    refine ⟨(F,σ), ?_⟩
    ext i
    change (F.enumeration (F.enumeration.symm (g i))).val = p i
    simp [g]

private theorem det_mul_rectangular_expand {n τ R : Type*}
    [Fintype n] [DecidableEq n] [Fintype τ] [CommRing R]
    (A : Matrix n τ R) (B : Matrix τ n R) :
    (A * B).det = ∑ p : n → τ, (A.submatrix id p).det * ∏ i, B (p i) i := by
  classical
  calc
    (A*B).det = ∑ p : n → τ, ∑ σ : Equiv.Perm n,
        (Equiv.Perm.sign σ : R) * ∏ i, A (σ i) (p i) * B (p i) i := by
      simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [det_apply', submatrix_apply, id_eq, Finset.prod_mul_distrib,
        Finset.sum_mul, mul_assoc]

private theorem det_mul_rectangular_embeddings {n τ R : Type*}
    [Fintype n] [DecidableEq n] [Fintype τ] [DecidableEq τ] [CommRing R]
    (A : Matrix n τ R) (B : Matrix τ n R) :
    (A*B).det = ∑ p : n ↪ τ, (A.submatrix id p).det * ∏ i, B (p i) i := by
  classical
  rw [det_mul_rectangular_expand]
  let f : (n → τ) → R := fun p => (A.submatrix id p).det * ∏ i, B (p i) i
  change (∑ p : n → τ, f p) = ∑ p : n ↪ τ, f p
  rw [← Finset.sum_subset (Finset.filter_subset Function.Injective Finset.univ)]
  · apply Finset.sum_bij (fun p hp => (⟨p,(Finset.mem_filter.mp hp).2⟩ : n ↪ τ))
    · exact fun _ _ => Finset.mem_univ _
    · intro p _ q _ he
      exact congrArg Function.Embedding.toFun he
    · intro p _
      exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.injective⟩,rfl⟩
    · intro p _
      rfl
  · intro p _ hp
    have h : ¬ Function.Injective p := by simpa using hp
    have hh : ∃ i j, ∃ _ : p i = p j, i ≠ j := by
      simpa only [Function.Injective, not_forall] using h
    obtain ⟨i,j,hij,hn⟩ := hh
    have hz : (A.submatrix id p).det = 0 := det_zero_of_column_eq hn (fun k => by
      change A k (p i) = A k (p j)
      rw [hij])
    simp [f, hz]

/-- Cauchy--Binet with actual finite subset indices, and the same middle
enumeration used once as columns and once as rows. -/
theorem corner_cauchyBinet {n τ R : Type*}
    [Fintype n] [DecidableEq n] [Fintype τ] [DecidableEq τ] [CommRing R]
    (A : Matrix n τ R) (B : Matrix τ n R) :
    (A*B).det = ∑ F : CornerExteriorFamily τ n,
      (A.submatrix id F.embedding).det * (B.submatrix F.embedding id).det := by
  classical
  rw [det_mul_rectangular_embeddings, ← (familyPermEquiv τ n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro F _
  rw [Matrix.det_apply (B.submatrix F.embedding id), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change (A.submatrix id (F.embedding ∘ σ)).det * (∏ i, B (F.embedding (σ i)) i) =
    (A.submatrix id F.embedding).det * (Equiv.Perm.sign σ • ∏ i, B (F.embedding (σ i)) i)
  rw [show A.submatrix id (F.embedding ∘ σ) = (A.submatrix id F.embedding).submatrix id σ from rfl,
    det_permute']
  simp [Units.smul_def, mul_assoc, mul_left_comm]

/-- The exterior matrix of a possibly rectangular matrix. -/
noncomputable def cornerExteriorMatrix {α β n R : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq α] [DecidableEq β] [CommRing R] (M : Matrix α β R) :
    Matrix (CornerExteriorFamily α n) (CornerExteriorFamily β n) R :=
  Matrix.of fun S T => (M.submatrix S.embedding T.embedding).det

theorem cornerExteriorMatrix_mul {α β γ n R : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq α] [Fintype β] [DecidableEq β] [DecidableEq γ] [CommRing R]
    (A : Matrix α β R) (B : Matrix β γ R) :
    (cornerExteriorMatrix (n := n) (A*B)) =
      (cornerExteriorMatrix (n := n) A) * (cornerExteriorMatrix (n := n) B) := by
  apply Matrix.ext
  intro S T
  exact corner_cauchyBinet (A.submatrix S.embedding id) (B.submatrix id T.embedding)

end IsingInAField
