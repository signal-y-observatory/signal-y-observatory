import SparseRelationSupport
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-! Exact uniform sampling of finite original spectra. A sample is a
d-element subset, not a list with replacement. Rank-local sparsity
bounds its nullity buckets; every distinct active relation is counted
once with its exact inclusion multiplicity. -/
namespace SpectrumRelationSampling

open Finset Module
open scoped Classical

noncomputable section
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]

def nullity (F : Type*) [Field F] [Module F V] (S : Finset V) : ℕ :=
  S.card - finrank F (Submodule.span F (S : Set V))

def bucket (F : Type*) [Field F] [Module F V] (P : Finset V) (d k : ℕ) : Finset (Finset V) :=
  (P.powersetCard d).filter (fun S => nullity F S=k)

def spanPool (F : Type*) [Field F] [Module F V] (P T : Finset V) : Finset V :=
  P.filter (fun x => x ∈ Submodule.span F (T : Set V))

/-- Each sample is recovered from one original spanning basis and its
remaining k original points. Sparsity is needed only at rank <= d. -/
theorem bucket_bound (P : Finset V) {d k C : ℕ} (hk : k≤d)
    (hs : ∀ W : Submodule F V, finrank F W ≤ d →
      (P.filter (fun x => x ∈ W)).card ≤ C*finrank F W) :
    (bucket F P d k).card ≤ P.card.choose (d-k)*(C*d)^k := by
  classical
  let E := bucket F P d k
  have hb (S : Finset V) : ∃ T : Finset V, S ∈ E →
      T ⊆ S ∧ T.card=d-k ∧
      Submodule.span F (T : Set V) = Submodule.span F (S : Set V) := by
    by_cases hS : S ∈ E
    · obtain ⟨T,hT,ht,hspan,_⟩ :=
        Submodule.exists_finset_span_eq_linearIndepOn F (S : Set V)
      obtain ⟨hsamp,hnull⟩ := mem_filter.mp hS
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hsamp
      have hTS : T ⊆ S := hT
      have hle := card_le_card hTS
      change S.card-finrank F (Submodule.span F (S : Set V))=k at hnull
      exact ⟨T,fun _ => ⟨hTS,by omega,hspan⟩⟩
    · exact ⟨∅,fun h => (hS h).elim⟩
  choose basis hb using hb
  let family (T : Finset V) := ({T} : Finset (Finset V)) ×ˢ
    (spanPool F P T).powersetCard k
  let D := (P.powersetCard (d-k)).biUnion family
  have hinj : E.card ≤ D.card := by
    apply card_le_card_of_injOn (fun S => (basis S,S\basis S))
    · intro S hS
      obtain ⟨hT,hcard,hspan⟩ := hb S hS
      obtain ⟨hsm,hnull⟩ := mem_filter.mp hS
      obtain ⟨hsub,hSsize⟩ := mem_powersetCard.mp hsm
      have hR : S\basis S ⊆ spanPool F P (basis S) := by
        intro x hx
        have hxS := (mem_sdiff.mp hx).1
        exact mem_filter.mpr ⟨hsub hxS,by rw [hspan]; exact Submodule.subset_span hxS⟩
      have hRsize : (S\basis S).card=k := by
        rw [card_sdiff_of_subset hT,hSsize,hcard]
        omega
      exact mem_biUnion.mpr ⟨basis S,mem_powersetCard.mpr ⟨hT.trans hsub,hcard⟩,
        mem_product.mpr ⟨mem_singleton_self _,mem_powersetCard.mpr ⟨hR,hRsize⟩⟩⟩
    · intro S hS T hT he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      change basis S = basis T at h1
      change S\basis S = T\basis T at h2
      calc
        S = (S\basis S) ∪ basis S := (sdiff_union_of_subset (hb S hS).1).symm
        _ = (T\basis T) ∪ basis T := by rw [h1] at h2; rw [h1,h2]
        _ = T := sdiff_union_of_subset (hb T hT).1
  have hcard (T : Finset V) (hT : T ∈ P.powersetCard (d-k)) :
      (family T).card ≤ (C*d).choose k := by
    have hTsize := (mem_powersetCard.mp hT).2
    have hr : finrank F (Submodule.span F (T : Set V)) ≤ d := by
      have hspan : finrank F (Submodule.span F (T : Set V)) ≤ T.card :=
        finrank_span_finset_le_card T
      omega
    have hpool : (spanPool F P T).card ≤ C*d :=
      (hs (Submodule.span F (T : Set V)) hr).trans (Nat.mul_le_mul_left _ hr)
    simp only [family,card_product,card_singleton,one_mul,card_powersetCard]
    exact Nat.choose_le_choose k hpool
  calc
    _ ≤ D.card := hinj
    _ ≤ (P.powersetCard (d-k)).card*(C*d).choose k :=
      card_biUnion_le_card_mul _ _ _ hcard
    _ = P.card.choose (d-k)*(C*d).choose k := by rw [card_powersetCard]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

/-- Exact finite binomial ratio, before normalization. -/
theorem choose_ratio (M d k : ℕ) (hk : k≤d) (hd : d≤M) :
    M.choose (d-k)*(M-d+1)^k ≤ M.choose d*d^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k≤d := by omega
    let j := d-(k+1)
    have hj : j+1=d-k := by dsimp [j]; omega
    have hgap : M-d+1≤M-j := by dsimp [j]; omega
    have hjd : j+1≤d := by dsimp [j]; omega
    have hrec : M.choose j*(M-j)=M.choose (d-k)*(j+1) := by
      rw [← Nat.choose_succ_right_eq,hj]
    change M.choose j*(M-d+1)^(k+1) ≤ _
    calc
      _ = (M.choose j*(M-d+1))*(M-d+1)^k := by rw [pow_succ]; ring
      _ ≤ (M.choose j*(M-j))*(M-d+1)^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgap)
      _ = (M.choose (d-k)*(M-d+1)^k)*(j+1) := by rw [hrec]; ring
      _ ≤ (M.choose d*d^k)*d := Nat.mul_le_mul (ih hk') hjd
      _ = _ := by rw [pow_succ]; ring

/-- Under a slightly stronger sampling margin, a nullity-k bucket
occupies at most 4^(-k) of the equally likely samples. -/
theorem bucket_tail (P : Finset V) {d k C : ℕ} (hk : k≤d) (hd : d≤P.card)
    (hs : ∀ W : Submodule F V, finrank F W ≤ d →
      (P.filter (fun x => x ∈ W)).card ≤ C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1) :
    4^k*(bucket F P d k).card ≤ P.card.choose d := by
  let M := P.card
  let q := M-d+1
  have hq : 0<q := by dsimp [q]; omega
  have hb := bucket_bound (F := F) P hk hs
  have hratio := choose_ratio M d k hk hd
  have hscaled : (4^k*(bucket F P d k).card)*q^k ≤ M.choose d*q^k := calc
    _ ≤ (4^k*(M.choose (d-k)*(C*d)^k))*q^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = (M.choose (d-k)*q^k)*(4*C*d)^k := by simp only [mul_pow]; ring
    _ ≤ (M.choose d*d^k)*(4*C*d)^k := Nat.mul_le_mul_right _ hratio
    _ = M.choose d*(4*C*d*d)^k := by simp only [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmargin k)
  exact Nat.le_of_mul_le_mul_right hscaled (Nat.pow_pos hq)

/-- Fixed polynomial moments are dominated by an exponential, with an
explicit constant depending only on the tuple length. -/
theorem polynomial_domination {r : ℕ} (hr : 0<r) (k : ℕ) :
    (r*k)^r ≤ ((r*r)^r*2^r)*2^k := by
  let z := k/r+1
  have hdiv := Nat.mod_add_div k r
  have hmod := Nat.mod_lt k hr
  have hkl : k≤r*z := by dsimp [z]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hku : r*z≤k+r := by dsimp [z]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hz : z≤2^z := (show z<2^z from Nat.lt_two_pow_self).le
  calc
    _ ≤ (r*(r*z))^r := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hkl) _
    _ = (r*r)^r*z^r := by simp only [mul_pow]; ring
    _ ≤ (r*r)^r*(2^z)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)
    _ = (r*r)^r*2^(r*z) := by rw [← pow_mul,mul_comm z r]
    _ ≤ (r*r)^r*2^(k+r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hku)
    _ = _ := by rw [pow_add]; ring

theorem reverse_geometric (d : ℕ) :
    (∑ k ∈ range (d+1), 2^(d-k))+1 = 2^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d+1+1=d+2 by omega,sum_range_succ]
    have he : (∑ k ∈ range (d+1), 2^(d+1-k)) =
        2*(∑ k ∈ range (d+1), 2^(d-k)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [show d+1-k=d-k+1 by omega,pow_succ]
      ring
    change (∑ k ∈ range (d+1), 2^(d+1-k))+2^(d+1-(d+1))+1 = 2^(d+2)
    rw [he,Nat.sub_self,pow_zero,pow_succ]
    omega

theorem bucket_moment (P : Finset V) {d r C : ℕ} (hr : 0<r) (hd : d≤P.card)
    (hs : ∀ W : Submodule F V, finrank F W ≤ d →
      (P.filter (fun x => x ∈ W)).card ≤ C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1) :
    (∑ S ∈ P.powersetCard d, (r*nullity F S)^r) ≤
      2*((r*r)^r*2^r)*P.card.choose d := by
  let B := P.card.choose d
  let A := (r*r)^r*2^r
  let f (k : ℕ) := (bucket F P d k).card*(r*k)^r
  have hdj : ((range (d+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (bucket F P d) := by
    intro i hi j hj hij
    change Disjoint (bucket F P d i) (bucket F P d j)
    rw [disjoint_left]
    intro S hSi hSj
    exact hij ((mem_filter.mp hSi).2.symm.trans (mem_filter.mp hSj).2)
  have he : (range (d+1)).biUnion (bucket F P d) = P.powersetCard d := by
    ext S
    constructor
    · intro hS
      obtain ⟨k,hk,hS⟩ := mem_biUnion.mp hS
      exact (mem_filter.mp hS).1
    · intro hS
      have hc := (mem_powersetCard.mp hS).2
      have hn : nullity F S ≤ d := by unfold nullity; omega
      exact mem_biUnion.mpr ⟨nullity F S,mem_range.mpr (by omega),mem_filter.mpr ⟨hS,rfl⟩⟩
  have hsum : (∑ S ∈ P.powersetCard d, (r*nullity F S)^r) = ∑ k ∈ range (d+1), f k := by
    rw [← he,sum_biUnion hdj]
    apply sum_congr rfl
    intro k hk
    calc
      _ = ∑ _S ∈ bucket F P d k, (r*k)^r := sum_congr rfl fun S hS => by
        rw [(mem_filter.mp hS).2]
      _ = _ := by simp [f]
  have hterm (k : ℕ) (hk : k∈range (d+1)) : 2^k*f k≤A*B := by
    have hk' : k≤d := by have := mem_range.mp hk; omega
    calc
      _ = (bucket F P d k).card*(2^k*(r*k)^r) := by simp [f]; ring
      _ ≤ (bucket F P d k).card*(2^k*(A*2^k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (polynomial_domination hr k))
      _ = A*(4^k*(bucket F P d k).card) := by rw [show (4:ℕ)=2*2 by decide,mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (bucket_tail (F := F) P hk' hd hs hmargin)
  have hscaled : 2^d*(∑ k ∈ range (d+1), f k) ≤ 2^d*(2*A*B) := calc
    _ = ∑ k ∈ range (d+1), 2^d*f k := by rw [mul_sum]
    _ = ∑ k ∈ range (d+1), 2^(d-k)*(2^k*f k) := by
      apply sum_congr rfl
      intro k hk
      have hk' : k≤d := by have := mem_range.mp hk; omega
      have hp : (2:ℕ)^(d-k)*2^k = 2^d := by rw [←pow_add,Nat.sub_add_cancel hk']
      calc
        2^d*f k = (2^(d-k)*2^k)*f k := congrArg (fun x : ℕ => x*f k) hp.symm
        _ = _ := Nat.mul_assoc _ _ _
    _ ≤ ∑ k ∈ range (d+1), 2^(d-k)*(A*B) :=
      sum_le_sum fun k hk => Nat.mul_le_mul_left _ (hterm k hk)
    _ = (∑ k ∈ range (d+1), 2^(d-k))*(A*B) := by rw [sum_mul]
    _ ≤ 2^(d+1)*(A*B) := Nat.mul_le_mul_right _ (by have := reverse_geometric d; omega)
    _ = _ := by rw [pow_succ]; ring
  rw [hsum]
  exact Nat.le_of_mul_le_mul_left hscaled (Nat.pow_pos (by decide))

/-- Distinct active relations indexed in the original spectrum. -/
def relations (P : Finset V) {r : ℕ} (w : Fin r → F) : Finset (Fin r → ↥P) :=
  univ.filter (fun a => Function.Injective a ∧ (∑ j, w j • (a j : V))=0)

def addresses {P : Finset V} {r : ℕ} (a : Fin r → ↥P) : Finset V :=
  univ.image (fun j => (a j : V))

def observed (P S : Finset V) {r : ℕ} (w : Fin r → F) : Finset (Fin r → ↥P) :=
  (relations P w).filter (fun a => addresses a ⊆ S)

theorem relation_addresses (P : Finset V) {r : ℕ} (w : Fin r → F)
    {a : Fin r → ↥P} (ha : a ∈ relations P w) :
    addresses a ⊆ P ∧ (addresses a).card=r := by
  have hinj := (mem_filter.mp ha).2.1
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (a j).property
  · unfold addresses
    rw [card_image_of_injective _ (fun i j h => hinj (Subtype.ext h))]
    simp

/-- Exact inclusion multiplicity for a fixed relation in the original
spectrum, counted over equally likely d-element subsets. -/
theorem exact_inclusion (P : Finset V) {r d : ℕ} (w : Fin r → F) (hr : r≤d) :
    (∑ S ∈ P.powersetCard d, (observed P S w).card) =
      (relations P w).card*(P.card-r).choose (d-r) := by
  have hcounts (a : Fin r → ↥P) (ha : a ∈ relations P w) :
      ((P.powersetCard d).filter (fun S => addresses a ⊆ S)).card =
        (P.card-r).choose (d-r) := by
    obtain ⟨hsub,hcard⟩ := relation_addresses P w ha
    rw [card_filter_powersetCard_subset _ _ _ hsub (by rw [hcard]; exact hr),hcard]
  calc
    _ = ∑ S ∈ P.powersetCard d, ∑ a ∈ relations P w,
        if addresses a ⊆ S then 1 else 0 := by simp only [observed,card_filter]
    _ = ∑ a ∈ relations P w, ∑ S ∈ P.powersetCard d,
        if addresses a ⊆ S then 1 else 0 := sum_comm
    _ = ∑ a ∈ relations P w,
        ((P.powersetCard d).filter (fun S => addresses a ⊆ S)).card := by
      simp only [card_filter]
    _ = _ := by rw [sum_congr rfl hcounts]; simp

/-- Transfer a global observed relation into the sample's original
address chart, with its multiplicity and signed equation unchanged. -/
theorem observed_bound (P S : Finset V) {r : ℕ} (w : Fin r → F)
    (hw : ∀ j, w j≠0) :
    (observed P S w).card ≤ (r*nullity F S)^r := by
  classical
  let e := Fintype.equivFin ↥S
  let v (i : Fin (Fintype.card ↥S)) : V := (e.symm i : ↥S)
  have hv : Set.range v = (S : Set V) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp [v]⟩
  let A := observed P S w
  have haS (a : ↥A) (j : Fin r) : (a.val j : V) ∈ S :=
    (mem_filter.mp a.property).2 (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  let f (a : ↥A) (j : Fin r) : Fin (Fintype.card ↥S) := e ⟨a.val j,haS a j⟩
  have hread (a : ↥A) (j : Fin r) : v (f a j) = (a.val j : V) := by simp [v,f]
  have hf (a : ↥A) : f a ∈ SparseRelationSupport.tuples v w := by
    have ha := (mem_filter.mp (mem_filter.mp a.property).1).2
    simp only [SparseRelationSupport.tuples,mem_filter,mem_univ,true_and]
    constructor
    · intro i j he
      apply ha.1
      apply Subtype.ext
      exact (hread a i).symm.trans ((congrArg v he).trans (hread a j))
    · simpa only [hread] using ha.2
  let g (a : ↥A) : ↥(SparseRelationSupport.tuples v w) := ⟨f a,hf a⟩
  have hg : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    funext j
    apply Subtype.ext
    have h := congrArg (fun z : ↥(SparseRelationSupport.tuples v w) => z.val j) he
    exact (hread a j).symm.trans ((congrArg v h).trans (hread b j))
  have hc : A.card ≤ (SparseRelationSupport.tuples v w).card := by
    simpa using Fintype.card_le_of_injective g hg
  have hb := SparseRelationSupport.distinct_tuple_bound v w hw
  rw [hv] at hb
  have hbound : (SparseRelationSupport.tuples v w).card ≤ (r*nullity F S)^r := by
    simpa only [Fintype.card_coe,nullity] using hb
  exact hc.trans hbound

theorem active_sampling_bound (P : Finset V) {r d : ℕ} (w : Fin r → F)
    (hr : r≤d) (hw : ∀ j, w j≠0) :
    (relations P w).card*(P.card-r).choose (d-r) ≤
      ∑ S ∈ P.powersetCard d, (r*nullity F S)^r := by
  rw [← exact_inclusion P w hr]
  exact sum_le_sum fun S _ => observed_bound P S w hw

/-- The original active relation count times its exact inclusion
multiplicity is bounded by a constant depending only on r times the
number of samples, under the explicit rank-local sampling margin. -/
theorem global_active_bound (P : Finset V) {r d C : ℕ} (w : Fin r → F)
    (hr : r≤d) (hr0 : 0<r) (hd : d≤P.card) (hw : ∀ j, w j≠0)
    (hs : ∀ W : Submodule F V, finrank F W ≤ d →
      (P.filter (fun x => x ∈ W)).card ≤ C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1) :
    (relations P w).card*(P.card-r).choose (d-r) ≤
      2*((r*r)^r*2^r)*P.card.choose d :=
  (active_sampling_bound P w hr hw).trans (bucket_moment (F := F) P hr0 hd hs hmargin)

/-- Remove the exact inclusion multiplicity using the binomial identity,
then express the bound with falling-factorial scale. No replacement
approximation is used. -/
theorem global_active_power_bound (P : Finset V) {r d C : ℕ} (w : Fin r → F)
    (hr : r≤d) (hr0 : 0<r) (hd : d≤P.card) (hw : ∀ j, w j≠0)
    (hs : ∀ W : Submodule F V, finrank F W ≤ d →
      (P.filter (fun x => x ∈ W)).card ≤ C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1) :
    (relations P w).card*(d+1-r)^r ≤
      2*((r*r)^r*2^r)*P.card^r := by
  let M := P.card
  let A := 2*((r*r)^r*2^r)
  let Q := (M-r).choose (d-r)
  have hQ : 0<Q := Nat.choose_pos (by dsimp [M]; omega)
  have h := global_active_bound P w hr hr0 hd hw hs hmargin
  have he : M.choose d * d.choose r = M.choose r * Q := Nat.choose_mul hr
  have hscaled : ((relations P w).card*d.choose r)*Q ≤ (A*M.choose r)*Q := calc
    _ = ((relations P w).card*Q)*d.choose r := by ring
    _ ≤ (A*M.choose d)*d.choose r := Nat.mul_le_mul_right _ h
    _ = _ := by rw [mul_assoc,he,← mul_assoc]
  have hc := Nat.le_of_mul_le_mul_right hscaled hQ
  calc
    _ ≤ (relations P w).card*d.descFactorial r :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial d r)
    _ = ((relations P w).card*d.choose r)*r.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ (A*M.choose r)*r.factorial := Nat.mul_le_mul_right _ hc
    _ = A*M.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow M r)

#print axioms global_active_power_bound
#print axioms global_active_bound
#print axioms bucket_moment
#print axioms bucket_bound
#print axioms bucket_tail
#print axioms exact_inclusion
#print axioms observed_bound
#print axioms active_sampling_bound

end
end SpectrumRelationSampling
