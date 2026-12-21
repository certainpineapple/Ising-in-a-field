import IsingInAField.CornerStepBondCoefficient
import IsingInAField.CornerPointUpdateDeterminant
import IsingInAField.CornerScanLeadingPath

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {a c : ℕ → ℕ}

private theorem cutBitSet_erase_iff (i : Fin N) (x y : Bits N) :
    (cornerCutBitSet x).erase i.val = (cornerCutBitSet y).erase i.val ↔
      ∀ j : Fin N, j ≠ i → x j = y j := by
  have hmem (z : Bits N) (j : Fin N) : j.val ∈ cornerCutBitSet z ↔ z j = true := by
    simp [cornerCutBitSet,Fin.val_inj]
  constructor
  · intro h j hj
    have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
    have hm : j.val ∈ (cornerCutBitSet x).erase i.val ↔
        j.val ∈ (cornerCutBitSet y).erase i.val := by rw [h]
    simp only [Finset.mem_erase,hne,true_and,hmem] at hm
    cases hx : x j <;> cases hy : y j <;> simp_all
  · intro h
    ext k
    by_cases hk : k < N
    · let j : Fin N := ⟨k,hk⟩
      change j.val ∈ (cornerCutBitSet x).erase i.val ↔ j.val ∈ (cornerCutBitSet y).erase i.val
      by_cases hj : j = i
      · simp [hj]
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp [Finset.mem_erase,hne,hmem,h j hj]
    · have hn (z : Bits N) : k ∉ cornerCutBitSet z := fun h =>
        hk (Finset.mem_range.mp (cornerCutBitSet_subset_range _ h))
      simp [Finset.mem_erase,hn]

private noncomputable def bitSetEquiv (F : ScanFamily N n) : n ≃ cornerFamilyOfBits F.embedding :=
  Equiv.ofBijective
    (fun j => ⟨cornerCutBitSet (F.embedding j),Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun i j h => F.embedding.injective (cornerCutBitSet_injective N (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp x.property
        exact ⟨j,Subtype.ext hj⟩⟩

/-- On a downward-closed family each occupied moving bit contributes a
factor 1−q². All other weights are the physical diagonal update weights. -/
theorem det_physicalScanStep_eval_spinBond (h : CornerFiniteMove N a c)
    (site : V N → Bool → K) (q : K) (hq : q ≠ 0) :
    ∃ i : Fin N, c i.val = a i.val+1 ∧ (∀ j < N, j ≠ i.val → c j = a j) ∧
      ∀ F : ScanFamily N n, CornerFamilyDownwardClosed (cornerFamilyOfBits F.embedding) →
        eval (fun _ => 1) (cornerExteriorMatrix (n := n)
          (physicalScanStep a c site (fun _ _ => cornerSpinBond q)) F F) =
        ∏ s : n, eval (fun _ => 1)
          (physicalScanStep a c site (fun _ _ => cornerSpinBond q) (F.embedding s) (F.embedding s)) *
          (if F.embedding s i then 1-q^2 else 1) := by
  classical
  obtain ⟨i,hi,hfix,hentry⟩ := physicalScanStep_eval_spinBond h site q
  refine ⟨i,hi,hfix,?_⟩
  intro F hF
  let U := physicalScanStep a c site (fun _ _ => cornerSpinBond q)
  let W := cornerFamilyOfBits F.embedding
  let P (x : W) : Bits N := F.embedding ((bitSetEquiv F).symm x)
  have hP (x : W) : cornerCutBitSet (P x) = x.val := by
    change ((bitSetEquiv F) ((bitSetEquiv F).symm x)).val = x.val
    rw [Equiv.apply_symm_apply]
  have hbit (x : W) : i.val ∈ x.val ↔ P x i = true := by
    rw [← hP x]
    simp [cornerCutBitSet,Fin.val_inj]
  let w (x : W) : K := q^(if P x i then 1 else 0)
  let g (x : W) : K := eval (fun _ => 1) (U (P x) (P x))
  let f (T : Finset ℕ) : K := if hT : T ∈ W then w ⟨T,hT⟩ * g ⟨T,hT⟩ else 0
  let D : Matrix W W K := Matrix.of fun S T => cornerPointUpdate i.val (q^2)⁻¹ f S T
  let M : Matrix W W K := Matrix.of fun S T => eval (fun _ => 1) (U (P S) (P T))
  have hD : M = Matrix.of (fun S T => w S * D S T) := by
    apply Matrix.ext
    intro S T
    change eval (fun _ => 1) (U (P S) (P T)) = _
    rw [hentry]
    simp only [D,Matrix.of_apply,cornerPointUpdate,← cutBitSet_erase_iff,hP,f,T.property,dif_pos]
    by_cases he : S.val.erase i.val = T.val.erase i.val
    · rw [if_pos he,if_pos he,cornerSpinBond_endpoint_split q hq]
      cases hS : P S i <;> cases hT : P T i <;>
        simp [U,w,g,hbit,hS,hT] <;> ac_rfl
    · rw [if_neg he,if_neg he,mul_zero]
  have hdet : eval (fun _ => 1) (cornerExteriorMatrix (n := n) U F F) = M.det := by
    change eval (fun _ => 1) (U.submatrix F.embedding F.embedding).det = M.det
    rw [RingHom.map_det]
    have hM : M = (((U.submatrix F.embedding F.embedding).map
        (eval (fun _ => 1))).submatrix (bitSetEquiv F).symm (bitSetEquiv F).symm) := rfl
    rw [hM,Matrix.det_submatrix_equiv_self]
    rfl
  have hf (x : W) : f x.val = w x * g x := by simp [f,x.property]
  change eval (fun _ => 1) (cornerExteriorMatrix (n := n) U F F) = _
  rw [hdet,hD,Matrix.det_mul_column,det_cornerPointUpdate_downwardClosed i.val (q^2)⁻¹ f W hF]
  simp_rw [hf, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_equiv (bitSetEquiv F).symm]
  intro x
  change w x * (w x * g x * (if i.val ∈ x.val then (q^2)⁻¹ - 1 else 1)) =
    g x * (if P x i then 1-q^2 else 1)
  cases hb : P x i
  · have hn : i.val ∉ x.val := by
      intro h
      have he := (hbit x).mp h
      rw [hb] at he
      contradiction
    simp [w,hb,hn]
  · have hm := (hbit x).mpr hb
    simp only [w,hb,hm,if_true,pow_one]
    field_simp
    ring

end CornerActualScan
end IsingInAField
