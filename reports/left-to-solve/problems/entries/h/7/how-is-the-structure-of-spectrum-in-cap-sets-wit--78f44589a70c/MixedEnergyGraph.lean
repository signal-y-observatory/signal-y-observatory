import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! An exact mixed-energy interface for the asymmetric step of Theorem 6.10.
It recovers the dense restricted difference graph on the smaller set.
The extraction of a small-difference subset from that graph is separate. -/

namespace MixedEnergyGraph

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def representations (B : Finset G) (q : G) : Finset G :=
  B.filter (fun b => b-q ∈ B)

def rep (B : Finset G) (q : G) : ℕ := (representations B q).card

def diff (p : G × G) : G := p.1-p.2

def tuples (B C : Finset G) : Finset ((G × G) × (G × G)) :=
  ((B ×ˢ C) ×ˢ (B ×ˢ C)).filter
    (fun p => p.1.1+p.1.2 = p.2.1+p.2.2)

def energy (B C : Finset G) : ℕ :=
  (tuples B C).card

def lift (p : G × G) : G ↪ ((G × G) × (G × G)) where
  toFun b := ((b-diff p,p.1),(b,p.2))
  inj' := by intro a b h; exact congrArg (fun z => z.2.1) h

def piece (B : Finset G) (p : G × G) : Finset ((G × G) × (G × G)) :=
  (representations B (diff p)).map (lift p)

theorem energy_eq_sum (B C : Finset G) :
    energy B C = ∑ p ∈ C ×ˢ C, rep B (diff p) := by
  have hrecover (p : G × G) (v : (G × G) × (G × G)) (hv : v ∈ piece B p) :
      (v.1.2,v.2.2) = p := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp hv
    cases p
    rfl
  have hd : ((C ×ˢ C : Finset (G × G)) : Set (G × G)).PairwiseDisjoint (piece B) := by
    intro p hp q hq hpq
    change Disjoint (piece B p) (piece B q)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hpq ((hrecover p v hv1).symm.trans (hrecover q v hv2))
  have he : (C ×ˢ C).biUnion (piece B) = tuples B C := by
    ext v
    constructor
    · intro hv
      obtain ⟨p,hp,hvp⟩ := mem_biUnion.mp hv
      obtain ⟨c1,c2⟩ := p
      obtain ⟨hc1,hc2⟩ := mem_product.mp hp
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hvp
      obtain ⟨hbB,hsub⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨hsub,hc1⟩,mem_product.mpr ⟨hbB,hc2⟩⟩,
        by change b-(c1-c2)+c1 = b+c2; abel⟩
    · intro hv
      rcases v with ⟨⟨b1,c1⟩,⟨b2,c2⟩⟩
      obtain ⟨hm,hrel⟩ := mem_filter.mp hv
      obtain ⟨h1,h2⟩ := mem_product.mp hm
      obtain ⟨hb1,hc1⟩ := mem_product.mp h1
      obtain ⟨hb2,hc2⟩ := mem_product.mp h2
      change b1+c1=b2+c2 at hrel
      have hb : b2-diff (c1,c2) = b1 := calc
        _ = (b2+c2)-c1 := by unfold diff; abel
        _ = (b1+c1)-c1 := by rw [hrel]
        _ = b1 := by simp
      refine mem_biUnion.mpr ⟨(c1,c2),mem_product.mpr ⟨hc1,hc2⟩,?_⟩
      refine mem_map.mpr ⟨b2,mem_filter.mpr ⟨hb2,by rwa [hb]⟩,?_⟩
      change ((b2-diff (c1,c2),c1),(b2,c2)) = ((b1,c1),(b2,c2))
      rw [hb]
  unfold energy
  rw [← he,card_biUnion hd]
  apply sum_congr rfl
  intro p hp
  simp [piece,rep]

theorem rep_le (B : Finset G) (q : G) : rep B q ≤ B.card :=
  card_le_card (filter_subset _ _)

def good (B C : Finset G) (t : ℕ) : Finset (G × G) :=
  (C ×ˢ C).filter (fun p => t ≤ rep B (diff p))

def popular (B : Finset G) (t : ℕ) : Finset G :=
  ((B ×ˢ B).image diff).filter (fun q => t ≤ rep B q)

theorem graph_restricted (B C : Finset G) {t : ℕ} (ht : 0 < t) :
    (good B C t).image diff ⊆ popular B t := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  have hpop := (mem_filter.mp hp).2
  have hnonempty : (representations B (diff p)).Nonempty :=
    card_pos.mp (ht.trans_le hpop)
  obtain ⟨b,hb⟩ := hnonempty
  obtain ⟨h1,h2⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(b,b-diff p),mem_product.mpr ⟨h1,h2⟩,?_⟩,hpop⟩
  simp [diff]

theorem energy_split_bound (B C : Finset G) (t : ℕ) :
    energy B C ≤ (good B C t).card*B.card + C.card^2*(t-1) := by
  rw [energy_eq_sum]
  let P := C ×ˢ C
  have hP : P.card = C.card^2 := by simp [P,pow_two]
  calc
    _ ≤ ∑ p ∈ P, ((if t ≤ rep B (diff p) then B.card else 0)+(t-1)) := by
      apply sum_le_sum
      intro p hp
      by_cases h : t ≤ rep B (diff p)
      · simp [h]; exact (rep_le B _).trans (Nat.le_add_right _ _)
      · simp [h]; omega
    _ = _ := by
      rw [sum_add_distrib]
      simp only [sum_ite, sum_const, nsmul_eq_mul]
      change (good B C t).card*B.card + P.card*(t-1) = _
      rw [hP]

def threshold (B : Finset G) (L : ℕ) : ℕ := B.card/(2*L)+1

/-- Mixed energy at least |B||C|^2/L yields at least |C|^2/(2L)
    original ordered pairs of C with popular differences in B. -/
theorem dense_restricted_graph (B C : Finset G) {L : ℕ} (hB : B.Nonempty)
    (hE : B.card*C.card^2 ≤ L*energy B C) :
    C.card^2 ≤ 2*L*(good B C (threshold B L)).card ∧
    (good B C (threshold B L)).image diff ⊆ popular B (threshold B L) := by
  let t := threshold B L
  have ht : 0 < t := by simp [t,threshold]
  refine ⟨?_,graph_restricted B C ht⟩
  have hu := energy_split_bound B C t
  have hloss : (2*L)*(t-1) ≤ B.card := by
    have ht' : t-1=B.card/(2*L) := by simp [t,threshold]
    rw [ht',Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hcharge : 2*(B.card*C.card^2) ≤
      B.card*(2*L*(good B C t).card) + B.card*C.card^2 := calc
    _ ≤ 2*(L*energy B C) := Nat.mul_le_mul_left _ hE
    _ ≤ 2*(L*((good B C t).card*B.card + C.card^2*(t-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
    _ = B.card*(2*L*(good B C t).card) + ((2*L)*(t-1))*C.card^2 := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hloss) _
  have hh : B.card*C.card^2 ≤ B.card*(2*L*(good B C t).card) := by omega
  exact Nat.le_of_mul_le_mul_left hh (card_pos.mpr hB)

#print axioms dense_restricted_graph

end MixedEnergyGraph
