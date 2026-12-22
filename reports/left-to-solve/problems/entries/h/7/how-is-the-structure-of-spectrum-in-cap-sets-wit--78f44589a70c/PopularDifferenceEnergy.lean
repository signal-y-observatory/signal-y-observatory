import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Exact two-level popular difference count, for the energy step in
Bateman–Katz Theorem 7.1. Every representation is an ordered tuple
of original points. The non-smoothing bound itself remains an input. -/

namespace PopularDifferenceEnergy

open Finset
variable {V W G : Type*} [DecidableEq V] [DecidableEq W] [AddCommGroup G] [DecidableEq G]

def fiber (S : Finset V) (f : V → W) (w : W) : Finset V :=
  S.filter (fun v => f v = w)

def pairMap (f : V → W) (p : V × V) : W × W := (f p.1,f p.2)

def diff (p : G × G) : G := p.1-p.2

def collisions (S : Finset V) (f : V → W) : Finset (V × V) :=
  (S ×ˢ S).filter (fun p => f p.1 = f p.2)

omit [DecidableEq V] in
theorem fiber_pair (S : Finset V) (f : V → W) (a b : W) :
    fiber (S ×ˢ S) (pairMap f) (a,b) = fiber S f a ×ˢ fiber S f b := by
  ext p
  rcases p with ⟨x,y⟩
  simp [fiber,pairMap,and_assoc,and_left_comm,and_comm]

theorem fiber_count (S : Finset V) (f : V → W) (T : Finset W) {m : ℕ}
    (h : ∀ w ∈ T, m ≤ (fiber S f w).card) :
    T.card*m ≤ S.card := by
  have hd : (T : Set W).PairwiseDisjoint (fiber S f) := by
    intro a ha b hb hab
    change Disjoint (fiber S f a) (fiber S f b)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hab ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hs : T.biUnion (fiber S f) ⊆ S := by
    intro v hv
    obtain ⟨w,hw,hvw⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hvw).1
  calc
    _ = ∑ _w ∈ T, m := by simp
    _ ≤ ∑ w ∈ T, (fiber S f w).card := sum_le_sum h
    _ = (T.biUnion (fiber S f)).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hs

theorem popular_collision_count (S : Finset V) (f : V → W) (T : Finset W) {m : ℕ}
    (h : ∀ w ∈ T, m ≤ (fiber S f w).card) :
    T.card*m^2 ≤ (collisions S f).card := by
  apply fiber_count (collisions S f) (fun p => f p.1) T
  intro w hw
  have he : fiber (collisions S f) (fun p => f p.1) w = fiber S f w ×ˢ fiber S f w := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [fiber,collisions,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,he⟩,hw⟩
      exact ⟨⟨ha,hw⟩,⟨hb,he.symm.trans hw⟩⟩
    · rintro ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩
      exact ⟨⟨⟨ha,hb⟩,ha'.trans hb'.symm⟩,ha'⟩
  rw [he,card_product,pow_two]
  exact Nat.mul_le_mul (h w hw) (h w hw)

def energy4 (D : Finset G) : ℕ := (collisions (D ×ˢ D) diff).card

def energy8 (S : Finset G) : ℕ :=
  (collisions ((S ×ˢ S) ×ˢ (S ×ˢ S)) (fun p => diff p.1 - diff p.2)).card

/-- The four popular difference witnesses are independent ordered pairs.
    Their images determine the exact balanced quadruple of differences. -/
theorem lift_energy (S D : Finset G) {m : ℕ}
    (hD : ∀ d ∈ D, m ≤ (fiber (S ×ˢ S) diff d).card) :
    energy4 D * m^4 ≤ energy8 S := by
  let V₀ := S ×ˢ S
  let f := pairMap (diff : G × G → G)
  let R := collisions (V₀ ×ˢ V₀) (fun p => diff p.1 - diff p.2)
  let T := collisions (D ×ˢ D) diff
  have hT (q : (G × G) × (G × G)) (hq : q ∈ T) :
      m^4 ≤ (fiber R (pairMap f) q).card := by
    rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩
    obtain ⟨hmem,hrel⟩ := mem_filter.mp hq
    obtain ⟨hm1,hm2⟩ := mem_product.mp hmem
    obtain ⟨ha,hb⟩ := mem_product.mp hm1
    obtain ⟨hc,hd⟩ := mem_product.mp hm2
    change a-b=c-d at hrel
    have he : fiber R (pairMap f) ((a,b),(c,d)) =
       fiber (V₀ ×ˢ V₀) f (a,b) ×ˢ fiber (V₀ ×ˢ V₀) f (c,d) := by
      ext p
      rcases p with ⟨⟨x,y⟩,⟨z,w⟩⟩
      simp only [fiber, R, collisions, mem_filter, mem_product, pairMap, f, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hxy,hzw⟩,_⟩,hread⟩
        exact ⟨⟨hxy,hread.1⟩,⟨hzw,hread.2⟩⟩
      · rintro ⟨⟨hxy,hx,hy⟩,⟨hzw,hz,hw⟩⟩
        refine ⟨⟨⟨hxy,hzw⟩,?_⟩,⟨⟨hx,hy⟩,⟨hz,hw⟩⟩⟩
        simpa only [hx,hy,hz,hw] using hrel
    rw [he,card_product]
    change m^4 ≤ (fiber (V₀ ×ˢ V₀) (pairMap diff) (a,b)).card *
      (fiber (V₀ ×ˢ V₀) (pairMap diff) (c,d)).card
    rw [fiber_pair,fiber_pair,card_product,card_product]
    calc
      _ = (m*m)*(m*m) := by ring
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (hD a ha) (hD b hb)) (Nat.mul_le_mul (hD c hc) (hD d hd))
  exact fiber_count R (pairMap f) T hT

/-- K consists of popular differences of already popular differences.
    The bound charges eight original point occurrences, not K alone. -/
theorem two_level_bound (S D K : Finset G) {m u : ℕ}
    (hD : ∀ d ∈ D, m ≤ (fiber (S ×ˢ S) diff d).card)
    (hK : ∀ k ∈ K, u ≤ (fiber (D ×ˢ D) diff k).card) :
    K.card*u^2*m^4 ≤ energy8 S := by
  exact (Nat.mul_le_mul_right _ (popular_collision_count (D ×ˢ D) diff K hK)).trans
    (lift_energy S D hD)

#print axioms two_level_bound

/-- Write A for the integer height scale (about N^alpha). The factors A^4
    cancel between the two popular-difference thresholds, giving a linear
    common-universe bound. All rounding/constant losses are explicit in B. -/
theorem universe_size {N A B m u k E : ℕ} (hN : 0 < N) (hA : 0 < A)
    (hm : N*A ≤ B*m) (hu : N^5 ≤ B*A^2*u)
    (hE : E ≤ B*N^15) (hk : k*u^2*m^4 ≤ E) :
    k ≤ B^7*N := by
  have hm4 : (N*A)^4 ≤ (B*m)^4 := Nat.pow_le_pow_left hm 4
  have hu2 : (N^5)^2 ≤ (B*A^2*u)^2 := Nat.pow_le_pow_left hu 2
  have hcancel : A^4 * N^14 ≤ A^4 * (B^6*u^2*m^4) := calc
    _ = (N^5)^2*(N*A)^4 := by ring
    _ ≤ (B*A^2*u)^2*(B*m)^4 := Nat.mul_le_mul hu2 hm4
    _ = _ := by ring
  have hpower : N^14 ≤ B^6*u^2*m^4 :=
    Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos hA)
  have hcharge : N^14*k ≤ N^14*(B^7*N) := calc
    _ ≤ (B^6*u^2*m^4)*k := Nat.mul_le_mul_right _ hpower
    _ = B^6*(k*u^2*m^4) := by ring
    _ ≤ B^6*E := Nat.mul_le_mul_left _ hk
    _ ≤ B^6*(B*N^15) := Nat.mul_le_mul_left _ hE
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hcharge (Nat.pow_pos hN)

theorem source_universe (S D K : Finset G) {N A B m u : ℕ}
    (hN : 0 < N) (hA : 0 < A)
    (hm : N*A ≤ B*m) (hu : N^5 ≤ B*A^2*u)
    (hD : ∀ d ∈ D, m ≤ (fiber (S ×ˢ S) diff d).card)
    (hK : ∀ k ∈ K, u ≤ (fiber (D ×ˢ D) diff k).card)
    (hE : energy8 S ≤ B*N^15) :
    K.card ≤ B^7*N :=
  universe_size hN hA hm hu hE (two_level_bound S D K hD hK)

#print axioms source_universe

/-- Match the paper's four-sums-on-each-side definition by an exact
    permutation of the eight retained coordinates. -/
abbrev Octuple (G : Type*) := ((G × G) × (G × G)) × ((G × G) × (G × G))

def swapSigns : Equiv.Perm (Octuple G) where
  toFun p := (((p.1.1.1,p.2.1.2),(p.2.2.1,p.1.2.2)),
    ((p.2.1.1,p.1.1.2),(p.1.2.1,p.2.2.2)))
  invFun p := (((p.1.1.1,p.2.1.2),(p.2.2.1,p.1.2.2)),
    ((p.2.1.1,p.1.1.2),(p.1.2.1,p.2.2.2)))
  left_inv := by rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩; rfl

def sum4 (p : (G × G) × (G × G)) : G := p.1.1+p.1.2+p.2.1+p.2.2

def sumEnergy8 (S : Finset G) : ℕ :=
  (collisions ((S ×ˢ S) ×ˢ (S ×ˢ S)) sum4).card

omit [DecidableEq G] in
private theorem sign_balance (a b c d e f g h : G) :
    (a-b)-(c-d)=(e-f)-(g-h) ↔ a+f+g+d=e+b+c+h := by
  constructor
  · intro hr
    calc
      _ = ((a-b)-(c-d))+(b+c+f+g) := by abel
      _ = ((e-f)-(g-h))+(b+c+f+g) := by rw [hr]
      _ = _ := by abel
  · intro hr
    calc
      _ = (a+f+g+d)-(b+c+f+g) := by abel
      _ = (e+b+c+h)-(b+c+f+g) := by rw [hr]
      _ = _ := by abel

theorem energy8_eq_sum (S : Finset G) : energy8 S = sumEnergy8 S := by
  let V₀ := (S ×ˢ S) ×ˢ (S ×ˢ S)
  let R := collisions V₀ (fun p => diff p.1 - diff p.2)
  let T := collisions V₀ sum4
  have hs (p : Octuple G) : p ∈ R ↔ swapSigns p ∈ T := by
    rcases p with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩
    change (((a,b),(c,d)),((e,f),(g,h))) ∈ R ↔ (((a,f),(g,d)),((e,b),(c,h))) ∈ T
    constructor
    · intro hp
      obtain ⟨hm,hr⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp hm
      obtain ⟨hab,hcd⟩ := mem_product.mp h1
      obtain ⟨hef,hgh⟩ := mem_product.mp h2
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨hc,hd⟩ := mem_product.mp hcd
      obtain ⟨he,hf⟩ := mem_product.mp hef
      obtain ⟨hg,hh⟩ := mem_product.mp hgh
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hf⟩,mem_product.mpr ⟨hg,hd⟩⟩,
         mem_product.mpr ⟨mem_product.mpr ⟨he,hb⟩,mem_product.mpr ⟨hc,hh⟩⟩⟩,
        (sign_balance a b c d e f g h).mp hr⟩
    · intro hp
      obtain ⟨hm,hr⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp hm
      obtain ⟨haf,hgd⟩ := mem_product.mp h1
      obtain ⟨heb,hch⟩ := mem_product.mp h2
      obtain ⟨ha,hf⟩ := mem_product.mp haf
      obtain ⟨hg,hd⟩ := mem_product.mp hgd
      obtain ⟨he,hb⟩ := mem_product.mp heb
      obtain ⟨hc,hh⟩ := mem_product.mp hch
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,mem_product.mpr ⟨hc,hd⟩⟩,
         mem_product.mpr ⟨mem_product.mpr ⟨he,hf⟩,mem_product.mpr ⟨hg,hh⟩⟩⟩,
        (sign_balance a b c d e f g h).mpr hr⟩
  have hm : R.map (swapSigns : Equiv.Perm (Octuple G)).toEmbedding = T := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact (hs q).mp hq
    · intro hp
      have hrec : swapSigns (swapSigns.symm p) = p := Equiv.apply_symm_apply _ _
      exact mem_map.mpr ⟨swapSigns.symm p, (hs _).mpr (hrec ▸ hp), hrec⟩
  change R.card = T.card
  rw [← hm,card_map]

#print axioms energy8_eq_sum

theorem source_universe_sum (S D K : Finset G) {N A B m u : ℕ}
    (hN : 0 < N) (hA : 0 < A)
    (hm : N*A ≤ B*m) (hu : N^5 ≤ B*A^2*u)
    (hD : ∀ d ∈ D, m ≤ (fiber (S ×ˢ S) diff d).card)
    (hK : ∀ k ∈ K, u ≤ (fiber (D ×ˢ D) diff k).card)
    (hE : sumEnergy8 S ≤ B*N^15) :
    K.card ≤ B^7*N := by
  apply source_universe S D K hN hA hm hu hD hK
  rwa [energy8_eq_sum]

#print axioms source_universe_sum

end PopularDifferenceEnergy
