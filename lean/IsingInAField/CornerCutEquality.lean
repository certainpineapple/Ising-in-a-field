import IsingInAField.CornerCutAverage

open scoped BigOperators

namespace IsingInAField

def cornerCutSplice (i : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j ≤ i then a j else b j

theorem cornerCutSplice_valid {a b : ℕ → ℕ} (ha : IsCornerCut a) (hb : IsCornerCut b)
    {i : ℕ} (h : a i = b i) : IsCornerCut (cornerCutSplice i a b) := by
  constructor
  · intro j
    unfold cornerCutSplice
    split
    · exact ha.1 j
    · exact hb.1 j
  · intro j
    by_cases hj : j+1 ≤ i
    · simpa [cornerCutSplice, hj, show j ≤ i by omega] using ha.2 j
    · by_cases hji : j ≤ i
      · have he : j = i := by omega
        subst j
        simpa [cornerCutSplice, hj, h] using hb.2 i
      · simpa [cornerCutSplice, hj, hji] using hb.2 j

theorem cornerCutSplice_cost_add (N i : ℕ) (m : ℕ → ℕ → ℕ) (a b : ℕ → ℕ) :
    cornerCutLayerCost N m (cornerCutSplice i a b) +
      cornerCutLayerCost N m (cornerCutSplice i b a) =
      cornerCutLayerCost N m a + cornerCutLayerCost N m b := by
  simp only [cornerCutLayerCost, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ≤ i <;> simp [cornerCutSplice, h, Nat.add_comm]

/-- Positive support of every consecutive pair in the common-grid law. -/
def CornerCutPrefixSupported (N : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i, i+1 < N → ∃ r < cornerCutGridSize i, cornerCutGridPair i r = (a i,a (i+1))

/-- Every cut whose transitions have positive grid mass is optimal when
the total multiplicity equals the lower bound for all admissible cuts.
This follows by splicing optimal cuts at common layer indices. -/
theorem cornerCut_cost_eq_of_supported_of_total_eq {N E : ℕ} (hN : 0 < N) (m : ℕ → ℕ → ℕ)
    (hE : ∀ a, IsCornerCut a → E ≤ cornerCutLayerCost N m a)
    (ht : cornerLayerTotal N m = E) {a : ℕ → ℕ} (ha : IsCornerCut a)
    (hs : CornerCutPrefixSupported N a) :
    cornerCutLayerCost N m a = E := by
  have hp : ∀ i < N, ∃ b : ℕ → ℕ, IsCornerCut b ∧ cornerCutLayerCost N m b = E ∧
      ∀ j ≤ i, b j = a j := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : 0 < cornerGlobalGridSize N := cornerGlobalGridSize_pos N
      have hb := cornerGlobalCut_isCornerCut hN h0
      refine ⟨_,hb,cornerGlobalCut_cost_eq_of_total_eq hN m hE ht h0,?_⟩
      intro j hj
      have hh : j = 0 := by omega
      subst j
      have := hb.1 0
      have := ha.1 0
      simp [cornerLayerWidth] at *
      omega
    | succ i ih =>
      intro hi
      obtain ⟨b,hb,hbc,hbp⟩ := ih (by omega)
      obtain ⟨r,hr,hrp⟩ := hs i hi
      obtain ⟨q,hq,hqp⟩ := exists_cornerGlobalCut_pair hi hr
      let c := cornerGlobalCut N q
      have hc : IsCornerCut c := cornerGlobalCut_isCornerCut hN hq
      have hcc : cornerCutLayerCost N m c = E := cornerGlobalCut_cost_eq_of_total_eq hN m hE ht hq
      have hcp : c i = a i ∧ c (i+1) = a (i+1) := Prod.mk_inj.mp (hqp.trans hrp)
      have hmatch : b i = c i := (hbp i le_rfl).trans hcp.1.symm
      have hv := cornerCutSplice_valid hb hc hmatch
      have hv' := cornerCutSplice_valid hc hb hmatch.symm
      have hsum := cornerCutSplice_cost_add N i m b c
      have h₁ := hE _ hv
      have h₂ := hE _ hv'
      refine ⟨cornerCutSplice i b c,hv,by omega,?_⟩
      intro j hj
      by_cases hj' : j ≤ i
      · simpa [cornerCutSplice, hj'] using hbp j hj'
      · have he : j = i+1 := by omega
        subst j
        simpa [cornerCutSplice, hj'] using hcp.2
  obtain ⟨b,_,hbc,hba⟩ := hp (N-1) (by omega)
  rw [← hbc]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hba i (by have := Finset.mem_range.mp hi; omega)]

private def lowerCornerPath (i b : ℕ) (t : Bool) (j : ℕ) : ℕ :=
  if j < i then min j b else if j = i then b + (if t then 1 else 0) else min j (b+1)

private theorem lowerCornerPath_bounds {i b : ℕ} (hb : b < i) (t : Bool) (j : ℕ) :
    lowerCornerPath i b t j ≤ j ∧ lowerCornerPath i b t j ≤ lowerCornerPath i b t (j+1) ∧
      lowerCornerPath i b t (j+1) ≤ lowerCornerPath i b t j+1 := by
  unfold lowerCornerPath
  split_ifs <;> omega

private theorem lowerCornerPath_valid {i b : ℕ} (hb : b < i) (t : Bool) :
    IsCornerCut (lowerCornerPath i b t) := by
  constructor
  · intro j
    have := (lowerCornerPath_bounds hb t j).1
    unfold cornerLayerWidth
    omega
  · intro j
    obtain ⟨h₁,h₂,h₃⟩ := lowerCornerPath_bounds hb t j
    omega

private theorem lowerCornerPath_supported {i b : ℕ} (hb : b < i) (t : Bool) (N : ℕ) :
    CornerCutPrefixSupported N (lowerCornerPath i b t) := by
  intro j _
  obtain ⟨h₁,h₂,h₃⟩ := lowerCornerPath_bounds hb t j
  have h := cornerCutGrid_lower_moves j _ h₁
  obtain he | he : lowerCornerPath i b t (j+1) = lowerCornerPath i b t j ∨
      lowerCornerPath i b t (j+1) = lowerCornerPath i b t j+1 := by omega
  · simpa only [he] using h.1
  · simpa only [he] using h.2

private def reflectCornerPath (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  2*i-a i

private theorem reflectCornerPath_valid {a : ℕ → ℕ} (ha : IsCornerCut a) :
    IsCornerCut (reflectCornerPath a) := by
  constructor
  · intro i
    unfold reflectCornerPath cornerLayerWidth
    omega
  · intro i
    have h₀ := ha.1 i
    have h₁ := ha.1 (i+1)
    unfold cornerLayerWidth at h₀ h₁
    obtain ⟨h₂,h₃,h₄,h₅⟩ := ha.2 i
    unfold reflectCornerPath
    refine ⟨by omega, by omega, ?_,?_⟩
    · intro h; have := h₅ (by omega); omega
    · intro h; have := h₄ (by omega); omega

private theorem reflectCornerPath_supported {N : ℕ} {a : ℕ → ℕ} (ha : CornerCutPrefixSupported N a) :
    CornerCutPrefixSupported N (reflectCornerPath a) := by
  intro i hi
  obtain ⟨r,hr,he⟩ := ha i hi
  refine ⟨cornerCutGridSize i-1-r,by omega,?_⟩
  rw [cornerCutGrid_reflect i r hr, he]
  simp [cornerLayerWidth, reflectCornerPath]

private theorem single_move_eq {N i : ℕ} (hi : i < N) (m : ℕ → ℕ → ℕ) {a b : ℕ → ℕ}
    (hcost : cornerCutLayerCost N m a = cornerCutLayerCost N m b)
    (he : ∀ j ≠ i, a j = b j) :
    m i (a i) = m i (b i) := by
  have hi' := Finset.mem_range.mpr hi
  unfold cornerCutLayerCost at hcost
  rw [← Finset.sum_erase_add _ _ hi', ← Finset.sum_erase_add _ _ hi'] at hcost
  have hsum :
      (∑ j ∈ (Finset.range N).erase i, cornerLayerWidth j * m j (a j)) =
        ∑ j ∈ (Finset.range N).erase i, cornerLayerWidth j * m j (b j) :=
    Finset.sum_congr rfl (fun j hj => by rw [he j (Finset.mem_erase.mp hj).1])
  rw [hsum] at hcost
  exact Nat.eq_of_mul_eq_mul_left (by unfold cornerLayerWidth; omega) (Nat.add_left_cancel hcost)

/-- Equality of the bound forces the multiplicity to be constant on every
layer, by single-site moves on optimal lower and reflected upper cuts. -/
theorem cornerLayer_const_of_total_eq {N E : ℕ} (hN : 0 < N) (m : ℕ → ℕ → ℕ)
    (hE : ∀ a, IsCornerCut a → E ≤ cornerCutLayerCost N m a)
    (ht : cornerLayerTotal N m = E) :
    ∀ i < N, ∀ b < cornerLayerWidth i, m i b = m i 0 := by
  intro i hi
  have hLower (b : ℕ) (hb : b < i) : m i b = m i (b+1) := by
    let a := lowerCornerPath i b false
    let c := lowerCornerPath i b true
    have ha := cornerCut_cost_eq_of_supported_of_total_eq hN m hE ht (lowerCornerPath_valid hb false)
      (lowerCornerPath_supported hb false N)
    have hc := cornerCut_cost_eq_of_supported_of_total_eq hN m hE ht (lowerCornerPath_valid hb true)
      (lowerCornerPath_supported hb true N)
    have he : ∀ j ≠ i, a j = c j := by intro j hj; simp [a,c,lowerCornerPath,hj]
    simpa [a,c,lowerCornerPath] using single_move_eq hi m (ha.trans hc.symm) he
  have hUpper (b : ℕ) (hb : b < i) : m i (2*i-b) = m i (2*i-(b+1)) := by
    let a := reflectCornerPath (lowerCornerPath i b false)
    let c := reflectCornerPath (lowerCornerPath i b true)
    have ha := cornerCut_cost_eq_of_supported_of_total_eq hN m hE ht
      (reflectCornerPath_valid (lowerCornerPath_valid hb false))
      (reflectCornerPath_supported (lowerCornerPath_supported hb false N))
    have hc := cornerCut_cost_eq_of_supported_of_total_eq hN m hE ht
      (reflectCornerPath_valid (lowerCornerPath_valid hb true))
      (reflectCornerPath_supported (lowerCornerPath_supported hb true N))
    have he : ∀ j ≠ i, a j = c j := by intro j hj; simp [a,c,reflectCornerPath,lowerCornerPath,hj]
    simpa [a,c,reflectCornerPath,lowerCornerPath] using single_move_eq hi m (ha.trans hc.symm) he
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    intro hb
    have hb' : b < cornerLayerWidth i := by omega
    have hstep : m i b = m i (b+1) := by
      by_cases hbi : b < i
      · exact hLower b hbi
      · have hr : 2*i-(b+1) < i := by unfold cornerLayerWidth at hb; omega
        have h := hUpper _ hr
        have h₁ : 2*i-(2*i-(b+1)) = b+1 := by unfold cornerLayerWidth at hb; omega
        have h₂ : 2*i-(2*i-(b+1)+1) = b := by unfold cornerLayerWidth at hb; omega
        rwa [h₁,h₂,eq_comm] at h
    exact hstep.symm.trans (ih hb')

end IsingInAField
