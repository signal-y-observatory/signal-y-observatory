import SpectrumRelationSampling
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Count full signed tuples by distinct active coefficients and canceled
addresses. A canceled address consumes two original positions. The
encoding retains all positions, including diagonals and repetitions. -/
namespace FullSpectrumMoment

open Finset Module
open scoped Classical
noncomputable section
variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [DecidableEq V]

def fullTuples (P : Finset V) {n : ℕ} (w : Fin n → F) : Finset (Fin n → ↥P) :=
  univ.filter (fun a => (∑ i, w i • (a i : V))=0)

def patterns (r : ℕ) : Finset (Fin r → F) :=
  univ.filter (fun w => ∀ i, w i≠0)

def budgets (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n+1) ×ˢ range (n+1)).filter (fun p => p.1+2*p.2≤n)

def encoded (P : Finset V) (n r c : ℕ) (w : Fin r → F) : Finset (Fin n → ↥P) :=
  ((SpectrumRelationSampling.relations P w ×ˢ (univ : Finset (Fin c → ↥P))) ×ˢ
    (univ : Finset (Fin n → Fin (r+c)))).image
      (fun a i => Fin.addCases a.1.1 a.1.2 (a.2 i))

def allEncoded (P : Finset V) (n : ℕ) : Finset (Fin n → ↥P) :=
  (budgets n).biUnion (fun p => (patterns (F := F) p.1).biUnion (encoded P n p.1 p.2))

/-- Construct an encoding using the original active and canceled address
sets. Every original tuple position can be recovered. -/
theorem full_covered (P : Finset V) {n : ℕ} (w : Fin n → F) (hw : ∀ i, w i≠0) :
    fullTuples P w ⊆ allEncoded (F := F) P n := by
  classical
  intro a ha
  let e := Fintype.equivFin ↥P
  let v (i : Fin (Fintype.card ↥P)) : V := (e.symm i : ↥P)
  let f (i : Fin n) : Fin (Fintype.card ↥P) := e (a i)
  let z := SparseRelationSupport.coeff w f
  let A := SparseRelationSupport.active z
  let C := (univ.image f)\A
  let r := A.card
  let c := C.card
  have hbudget : r+2*c≤n := SparseRelationSupport.canceled_budget w f hw
  have hA : A ⊆ univ.image f := SparseRelationSupport.coeff_active_subset w f
  let eA : ↥A ≃ Fin r := (Fintype.equivFin ↥A).trans (finCongr (by simp [r]))
  let eC : ↥C ≃ Fin c := (Fintype.equivFin ↥C).trans (finCongr (by simp [c]))
  let u (i : Fin r) : ↥P := e.symm (eA.symm i)
  let b (i : Fin c) : ↥P := e.symm (eC.symm i)
  let w' (i : Fin r) : F := z (eA.symm i)
  have hw' : ∀ i, w' i≠0 := fun i => (mem_filter.mp (eA.symm i).property).2
  have hu : Function.Injective u := by
    intro i j he
    apply eA.symm.injective
    apply Subtype.ext
    exact e.symm.injective he
  have hsum : (∑ i, z i • v i)=0 := by
    change SparseRelationSupport.read v (SparseRelationSupport.coeff w f)=0
    rw [SparseRelationSupport.coeff_read]
    have h0 := (mem_filter.mp ha).2
    simpa [v,f] using h0
  have hsumA : (∑ i ∈ A, z i • v i)=0 := by
    rw [sum_subset (subset_univ A)]
    · exact hsum
    · intro i hi hni
      have hz : z i=0 := by
        by_contra hne
        exact hni (mem_filter.mpr ⟨hi,hne⟩)
      simp [hz]
  have hsumU : (∑ i, w' i • (u i : V))=0 := by
    calc
      _ = ∑ i : ↥A, z i • v i := by
        exact Fintype.sum_equiv eA.symm _ _ (fun _ => rfl)
      _ = ∑ i ∈ A, z i • v i := Finset.sum_coe_sort A (fun i => z i • v i)
      _ = 0 := hsumA
  have hur : u ∈ SpectrumRelationSampling.relations P w' := by
    simp only [SpectrumRelationSampling.relations,mem_filter,mem_univ,true_and]
    exact ⟨hu,hsumU⟩
  have hpos (i : Fin n) : ∃ j : Fin (r+c), Fin.addCases u b j = a i := by
    have hi : f i ∈ univ.image f := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    by_cases h : f i ∈ A
    · refine ⟨Fin.castAdd c (eA ⟨f i,h⟩),?_⟩
      simp [u,f]
    · have hc : f i ∈ C := mem_sdiff.mpr ⟨hi,h⟩
      refine ⟨Fin.natAdd r (eC ⟨f i,hc⟩),?_⟩
      simp [b,f]
  choose pattern hp using hpos
  have hencode : a ∈ encoded P n r c w' := by
    refine mem_image.mpr ⟨((u,b),pattern),mem_product.mpr
      ⟨mem_product.mpr ⟨hur,mem_univ _⟩,mem_univ _⟩,?_⟩
    funext i
    exact hp i
  refine mem_biUnion.mpr ⟨(r,c),?_,mem_biUnion.mpr ⟨w',?_,hencode⟩⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hbudget⟩
  · exact mem_filter.mpr ⟨mem_univ _,hw'⟩

/-- A constant independent of the spectrum size and sample size. -/
def activeConstant (n : ℕ) : ℕ :=
  1+∑ r ∈ range (n+1), 2*((r*r)^r*2^r)

theorem active_uniform (P : Finset V) {n r d C Q : ℕ} (w : Fin r → F)
    (hrn : r≤n) (hnd : n≤d) (hd : d≤P.card) (hQ : 1≤Q)
    (hw : ∀ i, w i≠0)
    (hs : ∀ W : Submodule F V, finrank F W ≤ d →
      (P.filter (fun x => x ∈ W)).card ≤ C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1) (hscale : P.card≤Q*(d+1-n)) :
    (SpectrumRelationSampling.relations P w).card ≤ activeConstant n*Q^r := by
  by_cases hzero : r=0
  · subst r
    have hcard : (SpectrumRelationSampling.relations P w).card≤1 := by
      exact (card_le_card (filter_subset _ _)).trans (by simp)
    have hA : 1≤activeConstant n := by simp [activeConstant]
    simpa using hcard.trans hA
  · have hr : r≤d := hrn.trans hnd
    have h0 : 0<r := by omega
    have hden : 0<d+1-r := by omega
    have hA : 2*((r*r)^r*2^r)≤activeConstant n := by
      have hh : 2*((r*r)^r*2^r) ≤ ∑ i ∈ range (n+1), 2*((i*i)^i*2^i) :=
        single_le_sum (f := fun i : ℕ => 2*((i*i)^i*2^i)) (s := range (n+1))
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : r<n+1))
      exact hh.trans (by unfold activeConstant; omega)
    have hM : P.card≤Q*(d+1-r) := hscale.trans
      (Nat.mul_le_mul_left _ (by omega))
    have h := SpectrumRelationSampling.global_active_power_bound P w hr h0 hd hw hs hmargin
    have hscaled : (SpectrumRelationSampling.relations P w).card*(d+1-r)^r ≤
        (activeConstant n*Q^r)*(d+1-r)^r := calc
      _ ≤ 2*((r*r)^r*2^r)*P.card^r := h
      _ ≤ activeConstant n*P.card^r := Nat.mul_le_mul_right _ hA
      _ ≤ activeConstant n*(Q*(d+1-r))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
      _ = _ := by rw [mul_pow]; ring
    exact Nat.le_of_mul_le_mul_right hscaled (Nat.pow_pos hden)

theorem encoded_bound (P : Finset V) {n r c Q : ℕ} (w : Fin r → F)
    (hbudget : r+2*c≤n) (hQ : 1≤Q) (hM : P.card≤Q^2)
    (hactive : (SpectrumRelationSampling.relations P w).card≤activeConstant n*Q^r) :
    (encoded P n r c w).card ≤ activeConstant n*n^n*Q^n := by
  have hrc : r+c≤n := by omega
  have hc : (encoded P n r c w).card ≤
      (SpectrumRelationSampling.relations P w).card*P.card^c*(r+c)^n := by
    unfold encoded
    exact card_image_le.trans (by simp [Fintype.card_fun])
  calc
    _ ≤ _ := hc
    _ ≤ (activeConstant n*Q^r)*(Q^2)^c*n^n :=
      Nat.mul_le_mul (Nat.mul_le_mul hactive (Nat.pow_le_pow_left hM _))
        (Nat.pow_le_pow_left hrc _)
    _ = activeConstant n*n^n*Q^(r+2*c) := by rw [←pow_mul,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<Q) hbudget)

/-- Under the original rank-local sampling margin and explicit size
envelopes, the full signed moment is bounded, including every repeated
address and every canceled tuple. -/
theorem full_moment (P : Finset V) {n d C Q : ℕ} (w : Fin n → F)
    (hw : ∀ i, w i≠0) (hnd : n≤d) (hd : d≤P.card) (hQ : 1≤Q)
    (hs : ∀ W : Submodule F V, finrank F W ≤ d →
      (P.filter (fun x => x ∈ W)).card ≤ C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1)
    (hscale : P.card≤Q*(d+1-n)) (hM : P.card≤Q^2) :
    (fullTuples P w).card ≤
      (n+1)^2*(Fintype.card F)^n*activeConstant n*n^n*Q^n := by
  let D := activeConstant n*n^n*Q^n
  have hB : (budgets n).card ≤ (n+1)^2 := by
    unfold budgets
    exact (card_le_card (filter_subset _ _)).trans (by simp [pow_two])
  have hpattern (p : ℕ×ℕ) (hp : p∈budgets n) :
      ((patterns (F := F) p.1).biUnion (encoded P n p.1 p.2)).card ≤ (Fintype.card F)^n*D := by
    have hb := (mem_filter.mp hp).2
    have hrn : p.1≤n := by omega
    have hcount : (patterns (F := F) p.1).card ≤ (Fintype.card F)^n := by
      calc
        _ ≤ (univ : Finset (Fin p.1 → F)).card := card_le_card (filter_subset _ _)
        _ = (Fintype.card F)^p.1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr inferInstance) hrn
    have he (w' : Fin p.1 → F) (hw' : w'∈patterns (F := F) p.1) :
        (encoded P n p.1 p.2 w').card≤D :=
      encoded_bound P w' hb hQ hM
        (active_uniform P w' hrn hnd hd hQ (mem_filter.mp hw').2 hs hmargin hscale)
    exact (card_biUnion_le_card_mul _ _ _ he).trans (Nat.mul_le_mul_right _ hcount)
  calc
    _ ≤ (allEncoded (F := F) P n).card := card_le_card (full_covered P w hw)
    _ ≤ (budgets n).card*((Fintype.card F)^n*D) :=
      card_biUnion_le_card_mul _ _ _ hpattern
    _ ≤ (n+1)^2*((Fintype.card F)^n*D) := Nat.mul_le_mul_right _ hB
    _ = _ := by dsimp [D]; ring

def evenWeights (m : ℕ) : Fin (2*m) → F :=
  fun i => if i.val<m then 1 else -1

theorem even_energy (P : Finset V) {m d C Q : ℕ}
    (hmd : 2*m≤d) (hd : d≤P.card) (hQ : 1≤Q)
    (hs : ∀ W : Submodule F V, finrank F W ≤ d →
      (P.filter (fun x => x ∈ W)).card ≤ C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1)
    (hscale : P.card≤Q*(d+1-2*m)) (hM : P.card≤Q^2) :
    (fullTuples P (evenWeights (F := F) m)).card ≤
      (2*m+1)^2*(Fintype.card F)^(2*m)*activeConstant (2*m)*(2*m)^(2*m)*Q^(2*m) := by
  apply full_moment P (evenWeights m) _ hmd hd hQ hs hmargin hscale hM
  intro i
  unfold evenWeights
  split <;> simp

#print axioms full_covered
#print axioms active_uniform
#print axioms full_moment
#print axioms even_energy

end
end FullSpectrumMoment
