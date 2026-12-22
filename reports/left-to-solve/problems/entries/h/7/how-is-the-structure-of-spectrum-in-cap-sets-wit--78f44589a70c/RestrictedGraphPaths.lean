import MixedEnergyGraph

/-! Restricted difference graph path count. Four original oriented edge
labels recover every intermediate vertex when the source is fixed.
The endpoint difference is a signed sum of those labels. -/

namespace RestrictedGraphPaths

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def neighbors (C : Finset G) (E : Finset (G × G)) (x : G) : Finset G :=
  C.filter (fun y => (x,y) ∈ E)

def common (C : Finset G) (E : Finset (G × G)) (x z : G) : Finset G :=
  neighbors C E x ∩ neighbors C E z

def middles (U C : Finset G) (E : Finset (G × G)) (t : ℕ) (x y : G) : Finset G :=
  U.filter (fun z => t ≤ (common C E x z).card ∧ t ≤ (common C E z y).card)

abbrev Path (G : Type*) := G × (G × G)
abbrev Labels (G : Type*) := (G × G) × (G × G)

def branch (C : Finset G) (E : Finset (G × G)) (x y z : G) : Finset (Path G) :=
  {z} ×ˢ (common C E x z ×ˢ common C E z y)

def paths (U C : Finset G) (E : Finset (G × G)) (t : ℕ) (x y : G) : Finset (Path G) :=
  (middles U C E t x y).biUnion (branch C E x y)

omit [AddCommGroup G] in
theorem path_count (U C : Finset G) (E : Finset (G × G)) {t m : ℕ} (x y : G)
    (hm : m ≤ (middles U C E t x y).card) :
    m*t^2 ≤ (paths U C E t x y).card := by
  have hd : ((middles U C E t x y : Finset G) : Set G).PairwiseDisjoint (branch C E x y) := by
    intro i hi j hj hij
    change Disjoint (branch C E x y i) (branch C E x y j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 : p.1 = i := mem_singleton.mp (mem_product.mp hpi).1
    have h2 : p.1 = j := mem_singleton.mp (mem_product.mp hpj).1
    exact hij (h1.symm.trans h2)
  rw [paths,card_biUnion hd]
  calc
    _ ≤ (middles U C E t x y).card*t^2 := Nat.mul_le_mul_right _ hm
    _ = ∑ _z ∈ middles U C E t x y, t^2 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro z hz
      have hh := (mem_filter.mp hz).2
      rw [branch,card_product,card_product,card_singleton,one_mul,pow_two]
      exact Nat.mul_le_mul hh.1 hh.2

def labels (x y : G) (p : Path G) : Labels G :=
  ((x-p.2.1,p.1-p.2.1),(p.1-p.2.2,y-p.2.2))

def reading (l : Labels G) : G :=
  l.1.1-l.1.2+(l.2.1-l.2.2)

omit [DecidableEq G] in
theorem reading_labels (x y : G) (p : Path G) :
    reading (labels x y p) = x-y := by
  unfold reading labels
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]; abel

omit [DecidableEq G] in
theorem labels_injective (x y : G) : Function.Injective (labels x y) := by
  intro p q h
  rcases p with ⟨z,a,b⟩
  rcases q with ⟨z',a',b'⟩
  have ha : x-a=x-a' := congrArg (fun l : Labels G => l.1.1) h
  have hz : z-a=z'-a' := congrArg (fun l : Labels G => l.1.2) h
  have hb : z-b=z'-b' := congrArg (fun l : Labels G => l.2.1) h
  have hA : a=a' := by simpa using ha
  subst a'
  have hZ : z=z' := by simpa using hz
  subst z'
  have hB : b=b' := by simpa using hb
  subst b'
  rfl

def labelPool (K : Finset G) : Finset (Labels G) :=
  (K ×ˢ K) ×ˢ (K ×ˢ K)

def bucket (K : Finset G) (q : G) : Finset (Labels G) :=
  (labelPool K).filter (fun l => reading l = q)

theorem path_labels_mem (U C K : Finset G) (E : Finset (G × G)) (t : ℕ)
    (x y : G) (p : Path G) (hp : p ∈ paths U C E t x y)
    (hE : ∀ e ∈ E, e.1-e.2 ∈ K) :
    labels x y p ∈ bucket K (x-y) := by
  obtain ⟨z,hz,hp'⟩ := mem_biUnion.mp hp
  obtain ⟨hz',hab⟩ := mem_product.mp hp'
  have hz'' : p.1 = z := mem_singleton.mp hz'
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hax,haz⟩ := mem_inter.mp ha
  obtain ⟨hbz,hby⟩ := mem_inter.mp hb
  refine mem_filter.mpr ⟨?_,reading_labels x y p⟩
  change ((x-p.2.1,p.1-p.2.1),(p.1-p.2.2,y-p.2.2)) ∈ (K ×ˢ K) ×ˢ (K ×ˢ K)
  rw [hz'']
  exact mem_product.mpr ⟨mem_product.mpr ⟨hE _ (mem_filter.mp hax).2,
    hE _ (mem_filter.mp haz).2⟩,mem_product.mpr ⟨hE _ (mem_filter.mp hbz).2,
    hE _ (mem_filter.mp hby).2⟩⟩

def differences (T : Finset G) : Finset G := (T ×ˢ T).image (fun p => p.1-p.2)

/-- Each distinct endpoint difference is charged once, with at least
    m*t^2 independent choices of intermediate vertices. -/
theorem difference_bound (T U C K : Finset G) (E : Finset (G × G)) {t m : ℕ}
    (hE : ∀ e ∈ E, e.1-e.2 ∈ K)
    (hmid : ∀ x ∈ T, ∀ y ∈ T, m ≤ (middles U C E t x y).card) :
    (differences T).card*(m*t^2) ≤ K.card^4 := by
  have hp (q : G) (hq : q ∈ differences T) : m*t^2 ≤ (bucket K q).card := by
    obtain ⟨⟨x,y⟩,hxy,hq'⟩ := mem_image.mp hq
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change x-y=q at hq'
    rw [← hq']
    apply (path_count U C E x y (hmid x hx y hy)).trans
    exact card_le_card_of_injOn (labels x y)
      (fun p hp => path_labels_mem U C K E t x y p hp hE)
      (labels_injective x y).injOn
  have hd : ((differences T : Finset G) : Set G).PairwiseDisjoint (bucket K) := by
    intro a ha b hb hab
    change Disjoint (bucket K a) (bucket K b)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hab ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hs : (differences T).biUnion (bucket K) ⊆ labelPool K := by
    intro v hv
    obtain ⟨q,hq,hvq⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hvq).1
  calc
    _ = ∑ _q ∈ differences T, m*t^2 := by simp
    _ ≤ ∑ q ∈ differences T, (bucket K q).card := sum_le_sum hp
    _ = ((differences T).biUnion (bucket K)).card := (card_biUnion hd).symm
    _ ≤ (labelPool K).card := card_le_card hs
    _ = _ := by simp [labelPool]; ring

theorem mixed_difference_bound (B C T U : Finset G) (L t m : ℕ)
    (hmid : ∀ x ∈ T, ∀ y ∈ T,
      m ≤ (middles U C (MixedEnergyGraph.good B C (MixedEnergyGraph.threshold B L)) t x y).card) :
    (differences T).card*(m*t^2) ≤ (MixedEnergyGraph.popular B (MixedEnergyGraph.threshold B L)).card^4 := by
  apply difference_bound T U C _ _ (fun e he => ?_) hmid
  exact MixedEnergyGraph.graph_restricted B C (by simp [MixedEnergyGraph.threshold])
    (mem_image.mpr ⟨e,he,rfl⟩)

#print axioms mixed_difference_bound

def bad (U C : Finset G) (E : Finset (G × G)) (t : ℕ) (x : G) : Finset G :=
  U.filter (fun z => (common C E x z).card < t)

omit [AddCommGroup G] in
theorem common_symm (C : Finset G) (E : Finset (G × G)) (x y : G) :
    common C E x y = common C E y x := by
  unfold common
  rw [inter_comm]

omit [AddCommGroup G] in
theorem middle_lower (U C : Finset G) (E : Finset (G × G)) (t d : ℕ) (x y : G)
    (hx : (bad U C E t x).card ≤ d) (hy : (bad U C E t y).card ≤ d) :
    U.card-2*d ≤ (middles U C E t x y).card := by
  let S := bad U C E t x ∪ bad U C E t y
  have hcover : U ⊆ middles U C E t x y ∪ S := by
    intro z hz
    by_cases hzx : t ≤ (common C E x z).card
    · by_cases hzy : t ≤ (common C E z y).card
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,hzx,hzy⟩)
      · have hyz : (common C E y z).card < t := by
          rw [common_symm C E y z]
          omega
        exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,hyz⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,by omega⟩))
  have hs : S.card ≤ 2*d := by
    have h := card_union_le (bad U C E t x) (bad U C E t y)
    change (bad U C E t x ∪ bad U C E t y).card ≤ _
    omega
  have hU := (card_le_card hcover).trans (card_union_le _ _)
  omega

/-- Prune exactly the vertices whose bad degree exceeds d. The size loss
    is charged to actual bad pairs, not the ambient vertex count. -/
theorem prune (U C K : Finset G) (E : Finset (G × G)) (t d : ℕ)
    (hE : ∀ e ∈ E, e.1-e.2 ∈ K) :
    ∃ T ⊆ U,
      (U.card-T.card)*(d+1) ≤ ∑ x ∈ U, (bad U C E t x).card ∧
      (differences T).card*((U.card-2*d)*t^2) ≤ K.card^4 := by
  let T := U.filter (fun x => (bad U C E t x).card ≤ d)
  let R := U.filter (fun x => d < (bad U C E t x).card)
  have hsplit : T ∪ R = U := by
    ext x
    simp only [T,R,mem_union,mem_filter]
    by_cases hx : x ∈ U <;> simp [hx]; omega
  have hR : U.card-T.card ≤ R.card := by
    have h := card_union_le T R
    rw [hsplit] at h
    omega
  refine ⟨T,filter_subset _ _,?_,?_⟩
  · calc
      _ ≤ R.card*(d+1) := Nat.mul_le_mul_right _ hR
      _ = ∑ _x ∈ R, (d+1) := by simp
      _ ≤ ∑ x ∈ R, (bad U C E t x).card := by
        apply sum_le_sum
        intro x hx
        have hh := (mem_filter.mp hx).2
        omega
      _ ≤ ∑ x ∈ U, (bad U C E t x).card := sum_le_sum_of_subset (filter_subset _ _)
  · exact difference_bound T U C K E hE (fun x hx y hy =>
      middle_lower U C E t d x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)

/-- With at most one sixteenth of the ordered pairs bad, retain at least
    three quarters of U. Every retained pair has at least half of U as
    good intermediate vertices. -/
theorem prune_quarter (U C K : Finset G) (E : Finset (G × G)) (t : ℕ)
    (hU : U.Nonempty) (hE : ∀ e ∈ E, e.1-e.2 ∈ K)
    (hbad : 16*(∑ x ∈ U, (bad U C E t x).card) ≤ U.card^2) :
    ∃ T ⊆ U, 3*U.card ≤ 4*T.card ∧
      (differences T).card*((U.card-2*(U.card/4))*t^2) ≤ K.card^4 := by
  let d := U.card/4
  obtain ⟨T,hT,hlose,hdiff⟩ := prune U C K E t d hE
  refine ⟨T,hT,?_,hdiff⟩
  have hd : U.card ≤ 4*(d+1) := by
    have hdiv := Nat.mod_add_div U.card 4
    have hmod := Nat.mod_lt U.card (by decide : 0<4)
    dsimp [d]
    omega
  have hh : U.card*(4*(U.card-T.card)) ≤ U.card*U.card := calc
    _ ≤ (4*(d+1))*(4*(U.card-T.card)) := Nat.mul_le_mul_right _ hd
    _ = 16*((U.card-T.card)*(d+1)) := by ring
    _ ≤ 16*(∑ x ∈ U, (bad U C E t x).card) := Nat.mul_le_mul_left _ hlose
    _ ≤ U.card^2 := hbad
    _ = _ := by ring
  have hlose' := Nat.le_of_mul_le_mul_left hh (card_pos.mpr hU)
  have hcard := card_le_card hT
  omega

#print axioms prune_quarter

def column (C : Finset G) (E : Finset (G × G)) (v : G) : Finset G :=
  C.filter (fun x => (x,v) ∈ E)

omit [AddCommGroup G] in
theorem common_filter (C : Finset G) (E : Finset (G × G)) (x y : G) :
    common C E x y = C.filter (fun v => (x,v) ∈ E ∧ (y,v) ∈ E) := by
  ext v
  simp only [common,neighbors,mem_inter,mem_filter]
  tauto

omit [AddCommGroup G] in
theorem column_bad_count (C : Finset G) (E : Finset (G × G)) (t : ℕ) :
    (∑ v ∈ C, ∑ x ∈ column C E v, (bad (column C E v) C E t x).card) ≤
      (t-1)*C.card^2 := by
  classical
  let w (v : G) (p : G × G) : ℕ :=
    if (p.1,v) ∈ E ∧ (p.2,v) ∈ E ∧ (common C E p.1 p.2).card < t then 1 else 0
  have hv (v : G) : (∑ x ∈ column C E v, (bad (column C E v) C E t x).card) =
      ∑ p ∈ C ×ˢ C, w v p := by
    rw [sum_product]
    simp only [bad,card_filter,column,sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases hxe : (x,v) ∈ E
    · simp only [hxe,if_true]
      apply sum_congr rfl
      intro y hy
      by_cases hye : (y,v) ∈ E <;> simp [w,hxe,hye]
    · simp [w,hxe]
  have hw (p : G × G) : ∑ v ∈ C, w v p ≤ t-1 := by
    by_cases h : (common C E p.1 p.2).card < t
    · have he : (∑ v ∈ C, w v p) = (common C E p.1 p.2).card := by
        rw [common_filter,card_filter]
        simp [w,h]
      rw [he]
      omega
    · simp [w,h]
  calc
    _ = ∑ v ∈ C, ∑ p ∈ C ×ˢ C, w v p := sum_congr rfl (fun v _ => hv v)
    _ = ∑ p ∈ C ×ˢ C, ∑ v ∈ C, w v p := sum_comm
    _ ≤ ∑ _p ∈ C ×ˢ C, (t-1) := sum_le_sum fun p _ => hw p
    _ = _ := by simp [pow_two,Nat.mul_comm]

omit [AddCommGroup G] in
theorem column_count (C : Finset G) (E : Finset (G × G)) (hE : E ⊆ C ×ˢ C) :
    (∑ v ∈ C, (column C E v).card) = E.card := by
  have he : E = (C ×ˢ C).filter (fun p => p ∈ E) := by
    ext p
    exact ⟨fun hp => mem_filter.mpr ⟨hE hp,hp⟩,fun hp => (mem_filter.mp hp).2⟩
  conv_rhs => rw [he]
  rw [card_filter,sum_product]
  simp only [column,card_filter]
  rw [sum_comm]

def pathThreshold (C : Finset G) (Q : ℕ) : ℕ := C.card/(64*Q^2)+1

omit [AddCommGroup G] in
/-- Find a large original column with few bad ordered pairs. The graph's
    density is the only input to this averaging step. -/
theorem choose_column (C : Finset G) (E : Finset (G × G)) {Q : ℕ}
    (hC : C.Nonempty) (hQ : 0<Q) (hE : E ⊆ C ×ˢ C)
    (hdense : C.card^2 ≤ Q*E.card) :
    ∃ v ∈ C, C.card ≤ 2*Q*(column C E v).card ∧
      16*(∑ x ∈ column C E v, (bad (column C E v) C E (pathThreshold C Q) x).card) ≤
        (column C E v).card^2 := by
  classical
  let n := C.card
  let t := pathThreshold C Q
  let U (v : G) := column C E v
  let L := C.filter (fun v => n ≤ 2*Q*(U v).card)
  let b (v : G) := ∑ x ∈ U v, (bad (U v) C E t x).card
  have hmass : n^2 ≤ 2*Q*(∑ v ∈ L, (U v).card) := by
    have ht : n^2 ≤ Q*(∑ v ∈ C, (U v).card) := by
      simpa only [U,column_count C E hE] using hdense
    have hsplit : 2*Q*(∑ v ∈ C, (U v).card) ≤
        2*Q*(∑ v ∈ L, (U v).card)+n^2 := calc
      _ = ∑ v ∈ C, 2*Q*(U v).card := by rw [mul_sum]
      _ ≤ ∑ v ∈ C, ((if n ≤ 2*Q*(U v).card then 2*Q*(U v).card else 0)+n) := by
        apply sum_le_sum
        intro v hv
        by_cases hh : n ≤ 2*Q*(U v).card
        · simp [hh]
        · simp [hh]; omega
      _ = _ := by
        rw [sum_add_distrib]
        simp only [sum_ite,sum_const,nsmul_eq_mul]
        change (∑ v ∈ L, 2*Q*(U v).card)+C.card*n = _
        rw [← mul_sum]
        rw [pow_two]
    have h2 := Nat.mul_le_mul_left 2 ht
    rw [← mul_assoc] at h2
    omega
  have hn : 0<n := card_pos.mpr hC
  have hL : L.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty,mul_zero] at hmass
    exact (Nat.not_le_of_lt (Nat.pow_pos hn)) hmass
  have hquad : n^3 ≤ 4*Q^2*(∑ v ∈ L, (U v).card^2) := by
    have hlarge : n*(∑ v ∈ L,(U v).card) ≤ 2*Q*(∑ v ∈ L,(U v).card^2) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro v hv
      have hh := (mem_filter.mp hv).2
      calc
        _ ≤ (2*Q*(U v).card)*(U v).card := Nat.mul_le_mul_right _ hh
        _ = _ := by ring
    calc
      _ = n*n^2 := by ring
      _ ≤ n*(2*Q*(∑ v ∈ L,(U v).card)) := Nat.mul_le_mul_left _ hmass
      _ = (2*Q)*(n*(∑ v ∈ L,(U v).card)) := by ring
      _ ≤ (2*Q)*(2*Q*(∑ v ∈ L,(U v).card^2)) := Nat.mul_le_mul_left _ hlarge
      _ = _ := by ring
  by_contra! hnone
  have hstrict : (∑ v ∈ L,(U v).card^2) < 16*(∑ v ∈ L,b v) := by
    rw [mul_sum]
    apply sum_lt_sum
    · intro v hv
      have hh := mem_filter.mp hv
      exact (hnone v hh.1 hh.2).le
    · obtain ⟨v,hv⟩ := hL
      have hh := mem_filter.mp hv
      exact ⟨v,hv,hnone v hh.1 hh.2⟩
  have hall : (∑ v ∈ L,b v) ≤ (t-1)*n^2 := by
    exact (sum_le_sum_of_subset (filter_subset _ _)).trans (column_bad_count C E t)
  have hround : (64*Q^2)*(t-1) ≤ n := by
    have ht : t-1=n/(64*Q^2) := by simp [t,pathThreshold,n]
    rw [ht,Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hfinal : n^3 < n^3 := calc
    _ ≤ 4*Q^2*(∑ v ∈ L,(U v).card^2) := hquad
    _ < 4*Q^2*(16*(∑ v ∈ L,b v)) :=
      Nat.mul_lt_mul_of_pos_left hstrict (Nat.mul_pos (by decide) (Nat.pow_pos hQ))
    _ = (64*Q^2)*(∑ v ∈ L,b v) := by ring
    _ ≤ (64*Q^2)*((t-1)*n^2) := Nat.mul_le_mul_left _ hall
    _ = ((64*Q^2)*(t-1))*n^2 := by ring
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ hround
    _ = _ := by ring
  exact (Nat.lt_irrefl _) hfinal

#print axioms choose_column

/-- A restricted graph with density at least 1/Q and at most R*|C|
    edge differences gives a large subset with small differences.
    This is a polynomial-loss symmetric graph extraction, not the full
    arbitrary-ratio asymmetric Balog–Szemerédi–Gowers theorem. -/
theorem extract_small_differences (C K : Finset G) (E : Finset (G × G)) {Q R : ℕ}
    (hC : C.Nonempty) (hQ : 0<Q) (hE : E ⊆ C ×ˢ C)
    (hdense : C.card^2 ≤ Q*E.card) (hK : K.card ≤ R*C.card)
    (hlabels : ∀ e ∈ E, e.1-e.2 ∈ K) :
    ∃ T ⊆ C, C.card ≤ 8*Q*T.card ∧
      (differences T).card ≤ 131072*Q^6*R^4*T.card := by
  obtain ⟨v,hv,hcol,hbad⟩ := choose_column C E hC hQ hE hdense
  let U := column C E v
  let n := C.card
  let t := pathThreshold C Q
  have hn : 0<n := card_pos.mpr hC
  have hU : U.Nonempty := by
    apply card_pos.mp
    by_contra! hh
    have hz : U.card=0 := by omega
    change n ≤ 2*Q*U.card at hcol
    rw [hz,mul_zero] at hcol
    omega
  obtain ⟨T,hT,hkeep,hdiff⟩ := prune_quarter U C K E t hU hlabels hbad
  have hsize : n ≤ 8*Q*T.card := calc
    _ ≤ 2*Q*U.card := hcol
    _ ≤ 2*Q*(4*T.card) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  refine ⟨T,hT.trans (filter_subset _ _),hsize,?_⟩
  let m := U.card-2*(U.card/4)
  have hm : n ≤ 4*Q*m := calc
    _ ≤ 2*Q*U.card := hcol
    _ ≤ 2*Q*(2*m) := Nat.mul_le_mul_left _ (by dsimp [m]; omega)
    _ = _ := by ring
  have ht : n ≤ 64*Q^2*t := by
    have hb : 0<64*Q^2 := Nat.mul_pos (by decide) (Nat.pow_pos hQ)
    have hmod := Nat.mod_lt n hb
    have hdiv := Nat.mod_add_div n (64*Q^2)
    dsimp [t,pathThreshold]
    change n ≤ (64*Q^2)*(n/(64*Q^2)+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hscale : n^3 ≤ 16384*Q^5*(m*t^2) := calc
    _ = n*(n*n) := by ring
    _ ≤ (4*Q*m)*((64*Q^2*t)*(64*Q^2*t)) := Nat.mul_le_mul hm (Nat.mul_le_mul ht ht)
    _ = _ := by ring
  have hbound : n^3*(differences T).card ≤ n^3*(16384*Q^5*R^4*n) := calc
    _ ≤ (16384*Q^5*(m*t^2))*(differences T).card := Nat.mul_le_mul_right _ hscale
    _ = (16384*Q^5)*((differences T).card*(m*t^2)) := by ring
    _ ≤ (16384*Q^5)*K.card^4 := Nat.mul_le_mul_left _ hdiff
    _ ≤ (16384*Q^5)*(R*n)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)
    _ = _ := by ring
  have hfinal := Nat.le_of_mul_le_mul_left hbound (Nat.pow_pos hn)
  calc
    _ ≤ 16384*Q^5*R^4*n := hfinal
    _ ≤ 16384*Q^5*R^4*(8*Q*T.card) := Nat.mul_le_mul_left _ hsize
    _ = _ := by ring

theorem extract_from_mixed_graph (B C : Finset G) {L R : ℕ} (hB : B.Nonempty)
    (hC : C.Nonempty) (hL : 0<L)
    (henergy : B.card*C.card^2 ≤ L*MixedEnergyGraph.energy B C)
    (hpool : (MixedEnergyGraph.popular B (MixedEnergyGraph.threshold B L)).card ≤ R*C.card) :
    ∃ T ⊆ C, C.card ≤ 8*(2*L)*T.card ∧
      (differences T).card ≤ 131072*(2*L)^6*R^4*T.card := by
  obtain ⟨hden,hrestr⟩ := MixedEnergyGraph.dense_restricted_graph B C hB henergy
  apply extract_small_differences C (MixedEnergyGraph.popular B (MixedEnergyGraph.threshold B L))
    (MixedEnergyGraph.good B C (MixedEnergyGraph.threshold B L)) hC
    (Nat.mul_pos (by decide) hL) (filter_subset _ _) hden hpool
  intro e he
  exact hrestr (mem_image.mpr ⟨e,he,rfl⟩)

#print axioms extract_from_mixed_graph

end RestrictedGraphPaths
