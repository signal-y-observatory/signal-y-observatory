import PopularityScale

/-! Collapse a restricted quadruple to its exact difference while retaining
one offset as the recovery witness. Count the resulting incidences before
combining their common-endpoint fibers. No new membership is assumed for
the collapsed offset: it must belong to the original supplied pool. -/
namespace MixedPoolRecovery

open Finset MixedEnergyGraph PopularityScale

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def restricted (X Q K : Finset G) : Finset ((G × G) × (G × G)) :=
  (tuples X Q).filter (fun v => v.1.2-v.2.2 ∈ K)

def collapsed (X K : Finset G) : Finset (G × G) :=
  (X ×ˢ K).filter (fun p => p.1+p.2 ∈ X)

def reading (v : (G × G) × (G × G)) : (G × G) × G :=
  ((v.1.1,v.1.2-v.2.2),v.1.2)

/-- Fixing the starting point, difference, and first offset recovers both
endpoints and the second offset. -/
theorem collapse_bound (X Q K : Finset G) :
    (restricted X Q K).card ≤ (collapsed X K).card*Q.card := by
  rw [← card_product]
  apply card_le_card_of_injOn reading
  · intro v hv
    rcases v with ⟨⟨x,q⟩,⟨y,r⟩⟩
    obtain ⟨ht,hK⟩ := mem_filter.mp hv
    obtain ⟨hm,he⟩ := mem_filter.mp ht
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    obtain ⟨hx,hq⟩ := mem_product.mp h1
    obtain ⟨hy,hr⟩ := mem_product.mp h2
    change x+q=y+r at he
    have hxy : x+(q-r)=y := calc
      _ = (x+q)-r := by abel
      _ = (y+r)-r := by rw [he]
      _ = y := by simp
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hK⟩,?_⟩,hq⟩
    change x+(q-r) ∈ X
    rwa [hxy]
  · intro v hv w hw h
    rcases v with ⟨⟨x,q⟩,⟨y,r⟩⟩
    rcases w with ⟨⟨a,b⟩,⟨c,d⟩⟩
    change ((x,q-r),q) = ((a,b-d),b) at h
    have hx := congrArg (fun z : (G × G) × G => z.1.1) h
    have hq := congrArg (fun z : (G × G) × G => z.2) h
    have hdiff := congrArg (fun z : (G × G) × G => z.1.2) h
    change x=a at hx
    change q=b at hq
    change q-r=b-d at hdiff
    subst a
    subst b
    have hr : r=d := by
      have hh := congrArg (fun t : G => q-t) hdiff
      simpa using hh
    subst d
    have he := (mem_filter.mp ((mem_filter.mp hv).1)).2
    have hf := (mem_filter.mp ((mem_filter.mp hw).1)).2
    change x+q=y+r at he
    change x+q=c+r at hf
    have hy := add_right_cancel (he.symm.trans hf)
    subst c
    rfl

theorem collapsed_count (X K : Finset G) :
    (collapsed X K).card = ∑ x ∈ X, (offsetsAt X K x).card := by
  rw [collapsed,card_filter,sum_product]
  apply sum_congr rfl
  intro x hx
  rw [offsetsAt,card_filter]

/-- The mass of distinct difference equations supplies mixed energy with
the original pool, rather than with the varying local offset set. -/
theorem collapsed_energy (X K : Finset G) :
    (collapsed X K).card^2 ≤ X.card*energy X K := by
  rw [collapsed_count]
  have hcs : (∑ x ∈ X, (offsetsAt X K x).card)^2 ≤
      X.card*(∑ x ∈ X, (offsetsAt X K x).card^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) X (fun _ => 1)
      (fun x => (offsetsAt X K x).card)
  exact hcs.trans (Nat.mul_le_mul_left _ (pair_count X K))

/-- Either the local offset count or any valid upper bound on it can be
used as the projection multiplicity. -/
theorem recovered_energy (X Q K : Finset G) {M : ℕ} (hQ : Q.card ≤ M) :
    (restricted X Q K).card^2 ≤ M^2*(X.card*energy X K) := calc
  _ ≤ ((collapsed X K).card*Q.card)^2 :=
    Nat.pow_le_pow_left (collapse_bound X Q K) 2
  _ ≤ ((collapsed X K).card*M)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hQ) 2
  _ = M^2*(collapsed X K).card^2 := by ring
  _ ≤ _ := Nat.mul_le_mul_left _ (collapsed_energy X K)

/-- The reflected translate a-B retains the same differences, with the
two original endpoints interchanged. -/
theorem reflected_rep_bound (X B : Finset G) (a q : G)
    (hsub : ∀ x ∈ X, a-x ∈ B) : rep X q ≤ rep B q := by
  unfold rep
  apply card_le_card_of_injOn (fun x => a-(x-q))
  · intro x hx
    obtain ⟨hx,hxq⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hsub _ hxq,?_⟩
    have he : a-(x-q)-q = a-x := by abel
    rw [he]
    exact hsub _ hx
  · intro x hx y hy h
    have h' := congrArg (fun z : G => a-z+q) h
    simpa using h'

/-- A popular local difference is a member of the original block's
popular pool, not merely a coincident reading. -/
theorem local_popular_in_block (X B : Finset G) (a q : G) {t : ℕ}
    (ht : 0<t) (hsub : ∀ x ∈ X, a-x ∈ B) (hpop : t ≤ rep X q) :
    q ∈ popular B t := by
  have hr := hpop.trans (reflected_rep_bound X B a q hsub)
  obtain ⟨b,hb⟩ := card_pos.mp (ht.trans_le hr)
  obtain ⟨hbB,hbq⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(b,b-q),mem_product.mpr ⟨hbB,hbq⟩,
    by simp [diff]⟩,hr⟩

/-- Independent source pieces may contribute to one energy bound without
counting a quadruple twice; all their original coordinates lie in D. -/
theorem disjoint_energy {I : Type*} (J : Finset I) (D K : Finset G)
    (S : I → Finset G) (hsub : ∀ j ∈ J, S j ⊆ D)
    (hdis : (J : Set I).PairwiseDisjoint S) :
    (∑ j ∈ J, energy (S j) K) ≤ energy D K := by
  classical
  have hpair : (J : Set I).PairwiseDisjoint (fun j => tuples (S j) K) := by
    intro i hi j hj hij
    change Disjoint (tuples (S i) K) (tuples (S j) K)
    rw [Finset.disjoint_left]
    intro v hv hw
    have hvi := (mem_product.mp (mem_product.mp (mem_filter.mp hv).1).1).1
    have hvj := (mem_product.mp (mem_product.mp (mem_filter.mp hw).1).1).1
    exact (Finset.disjoint_left.mp (hdis hi hj hij)) hvi hvj
  have hcover : J.biUnion (fun j => tuples (S j) K) ⊆ tuples D K := by
    intro v hv
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hmem,he⟩ := mem_filter.mp hv
    obtain ⟨h1,h2⟩ := mem_product.mp hmem
    obtain ⟨hx,hq⟩ := mem_product.mp h1
    obtain ⟨hy,hr⟩ := mem_product.mp h2
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hsub j hj hx,hq⟩,mem_product.mpr ⟨hsub j hj hy,hr⟩⟩,he⟩
  unfold energy
  rw [← card_biUnion hpair]
  exact card_le_card hcover

/-- Refine to genuinely popular differences in D. The discarded pairs
can account for at most |K|²(t-1) of the mixed energy. -/
theorem retain_second_level (D K : Finset G) (t : ℕ) :
    energy D K ≤ (∑ p ∈ good D K t, rep D (diff p)) + K.card^2*(t-1) := by
  rw [energy_eq_sum]
  let P := K ×ˢ K
  have hP : P.card = K.card^2 := by simp [P,pow_two]
  calc
    _ ≤ ∑ p ∈ P, ((if t ≤ rep D (diff p) then rep D (diff p) else 0)+(t-1)) := by
      apply sum_le_sum
      intro p hp
      by_cases h : t ≤ rep D (diff p)
      · simp [h]
      · simp [h]; omega
    _ = _ := by
      rw [sum_add_distrib]
      simp only [sum_ite, sum_const, nsmul_eq_mul]
      change (∑ p ∈ good D K t, rep D (diff p)) + P.card*(t-1) = _
      rw [hP]

/-- Discarding local low-popularity pairs loses only the explicit
threshold allowance. Every surviving label belongs to the original
block pool by the reflected-translate recovery. -/
theorem restrict_from_block (X Q B : Finset G) (a : G) {t : ℕ}
    (ht : 0<t) (hsub : ∀ x ∈ X, a-x ∈ B) :
    energy X Q ≤ (restricted X Q (popular B t)).card+Q.card^2*(t-1) := by
  let E := good X Q t
  have hrecover (p : G × G) (v : (G × G) × (G × G))
      (hv : v ∈ piece X p) : (v.1.2,v.2.2) = p := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp hv
    cases p
    rfl
  have hd : (E : Set (G × G)).PairwiseDisjoint (piece X) := by
    intro p hp q hq hpq
    change Disjoint (piece X p) (piece X q)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hpq ((hrecover p v hv1).symm.trans (hrecover q v hv2))
  have hcover : E.biUnion (piece X) ⊆ restricted X Q (popular B t) := by
    intro v hv
    obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hm,hpop⟩ := mem_filter.mp hp
    rcases p with ⟨q,r⟩
    obtain ⟨hq,hr⟩ := mem_product.mp hm
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    obtain ⟨hB,hsubB⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hsubB,hq⟩,mem_product.mpr ⟨hB,hr⟩⟩,?_⟩,?_⟩
    · change b-(q-r)+q = b+r
      abel
    · change q-r ∈ popular B t
      exact local_popular_in_block X B a (q-r) ht hsub hpop
  have hcount : (∑ p ∈ E, rep X (diff p)) ≤ (restricted X Q (popular B t)).card := by
    calc
      _ = ∑ p ∈ E, (piece X p).card := by simp [piece,rep]
      _ = (E.biUnion (piece X)).card := (card_biUnion hd).symm
      _ ≤ _ := card_le_card hcover
  exact (retain_second_level X Q t).trans (Nat.add_le_add_right hcount _)

/-- End-to-end recovery of local mixed energy from a reflected block,
with the threshold loss charged before squaring. -/
theorem recovered_from_block (X Q B : Finset G) (a : G) {t M : ℕ}
    (ht : 0<t) (hsub : ∀ x ∈ X, a-x ∈ B) (hQ : Q.card ≤ M) :
    (energy X Q-Q.card^2*(t-1))^2 ≤
      M^2*(X.card*energy X (popular B t)) := by
  have h := restrict_from_block X Q B a ht hsub
  have hkeep : energy X Q-Q.card^2*(t-1) ≤
      (restricted X Q (popular B t)).card := by omega
  exact (Nat.pow_le_pow_left hkeep 2).trans
    (recovered_energy X Q (popular B t) hQ)

/-- The checked first-level size budget controls the discarded energy.
When that loss is at most half the original energy, the retained
quadruples use only second-level popular differences of D. -/
theorem second_level_mass (D K : Finset G) {t L : ℕ}
    (ht : 0<t) (hK : K.card ≤ L)
    (hbudget : 2*(L^2*(t-1)) ≤ energy D K) :
    energy D K ≤ 2*(∑ p ∈ good D K t, rep D (diff p)) ∧
    (good D K t).image diff ⊆ popular D t := by
  have hdrop : K.card^2*(t-1) ≤ L^2*(t-1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK 2)
  have h := retain_second_level D K t
  exact ⟨by omega,graph_restricted D K ht⟩

#print axioms second_level_mass
#print axioms recovered_from_block
#print axioms restrict_from_block
#print axioms local_popular_in_block
#print axioms collapse_bound
#print axioms recovered_energy
#print axioms disjoint_energy
#print axioms retain_second_level

end MixedPoolRecovery
