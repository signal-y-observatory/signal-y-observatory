import BlockingOddParabolas

/-! Remove the coefficient-sum restriction. A normalized triple of
pure quadratic graphs succeeds at q=13, but no such triple works at
q=19 with cap six. These are exact field-chart results, not a uniform
obstruction to odd-characteristic blocking sets. -/
namespace Erdos1159UnrestrictedTriples
open Finset Erdos1159ThreeParabolas Erdos1159OddParabolas
variable {F : Type*} [Field F]

def Covered3 (c d e a b : F) : Prop :=
  (∃ x, reading c a x=b) ∨ (∃ x, reading d a x=b) ∨ (∃ x, reading e a x=b)

def Missed3 (c d e a b : F) : Prop :=
  ∀ x, reading c a x≠b ∧ reading d a x≠b ∧ reading e a x≠b

theorem missed_not_covered (c d e a b : F) (h : Missed3 c d e a b) :
    ¬ Covered3 c d e a b := by
  rintro (⟨x,hx⟩|⟨x,hx⟩|⟨x,hx⟩)
  · exact (h x).1 hx
  · exact (h x).2.1 hx
  · exact (h x).2.2 hx

/-- Nonzero slopes are exact coordinate rescalings of slope one. -/
theorem covered_scale (c d e a b : F) (ha : a≠0)
    (h : Covered3 c d e 1 (b/a^2)) : Covered3 c d e a b := by
  have lift (f : F) (x : F) (hx : reading f 1 x=b/a^2) :
      reading f a (a*x)=b := by
    rw [slope_scale,hx]
    field_simp [ha]
  rcases h with ⟨x,hx⟩|⟨x,hx⟩|⟨x,hx⟩
  · exact Or.inl ⟨a*x,lift c x hx⟩
  · exact Or.inr (Or.inl ⟨a*x,lift d x hx⟩)
  · exact Or.inr (Or.inr ⟨a*x,lift e x hx⟩)

theorem missed_scale3 (c d e a b : F) (ha : a≠0)
    (h : Missed3 c d e 1 b) : Missed3 c d e a (a^2*b) := by
  intro x
  have he : a*(x/a)=x := by field_simp [ha]
  have hs (f : F) : reading f a x=a^2*reading f 1 (x/a) := by
    simpa only [he] using slope_scale f a (x/a)
  have hn (f : F) (h' : reading f 1 (x/a)≠b) :
      reading f a x≠a^2*b := by
    intro hh
    apply h'
    exact mul_left_cancel₀ (pow_ne_zero 2 ha) (by rw [←hs,hh])
  exact ⟨hn c (h (x/a)).1,hn d (h (x/a)).2.1,hn e (h (x/a)).2.2⟩

/-- Normalize any nonzero first coefficient without moving the
original witness set into a different problem. -/
theorem missed_normalize (c d e b : F) (hc : c≠0)
    (h : Missed3 1 (d/c) (e/c) 1 b) : Missed3 c d e 1 (b/c) := by
  intro x
  have he : c*(b/c)=b := by field_simp [hc]
  have hn (f : F) (h' : reading (f/c) 1 (c*x)≠b) : reading f 1 x≠b/c := by
    intro hh
    apply h'
    rw [normalize_coefficient f c x hc,hh,he]
  refine ⟨hn c ?_,hn d (h (c*x)).2.1,hn e (h (c*x)).2.2⟩
  rw [div_self hc]
  exact (h (c*x)).1

section Finite
variable [Fintype F]
open scoped Classical

noncomputable def triple (c d e : F) : Finset (F×F) :=
  graph c ∪ graph d ∪ graph e

theorem triple_mem (c d e : F) (p : F×F) :
    p∈triple c d e ↔ p.2=c*p.1^2 ∨ p.2=d*p.1^2 ∨ p.2=e*p.1^2 := by
  simp [triple,graph_mem]

/-- Actual original point coverage is equivalent to the readings. -/
theorem cover_iff_point (c d e a b : F) :
    Covered3 c d e a b ↔ ∃ p∈triple c d e, p.2-a*p.1=b := by
  constructor
  · rintro (⟨x,hx⟩|⟨x,hx⟩|⟨x,hx⟩)
    · exact ⟨(x,c*x^2),(triple_mem _ _ _ _).mpr (Or.inl rfl),hx⟩
    · exact ⟨(x,d*x^2),(triple_mem _ _ _ _).mpr (Or.inr (Or.inl rfl)),hx⟩
    · exact ⟨(x,e*x^2),(triple_mem _ _ _ _).mpr (Or.inr (Or.inr rfl)),hx⟩
  · rintro ⟨p,hp,hl⟩
    rcases (triple_mem c d e p).mp hp with h|h|h
    · exact Or.inl ⟨p.1,by unfold reading; rw [←h]; exact hl⟩
    · exact Or.inr (Or.inl ⟨p.1,by unfold reading; rw [←h]; exact hl⟩)
    · exact Or.inr (Or.inr ⟨p.1,by unfold reading; rw [←h]; exact hl⟩)

/-- Reflecting the two x witnesses bounds each original graph line
by two, in arbitrary characteristic. -/
theorem graph_slope_cap (c a b : F) (hc : c≠0) :
    ((graph c).filter fun p => p.2-a*p.1=b).card≤2 := by
  let S : Finset F := Finset.univ.filter (fun x => reading c a x=b)
  have hl : ((graph c).filter fun p => p.2-a*p.1=b).card≤S.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hg,hb⟩ := Finset.mem_filter.mp hp
      have hg' := (graph_mem c p).mp hg
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      unfold reading
      rw [←hg']; exact hb
    · intro p hp q hq h
      apply Prod.ext h
      rw [(graph_mem c p).mp (Finset.mem_filter.mp hp).1,
          (graph_mem c q).mp (Finset.mem_filter.mp hq).1,h]
  apply hl.trans
  by_cases h : ∃ x, reading c a x=b
  · obtain ⟨x,hx⟩ := h
    unfold S
    rw [reflected_fiber_count c a b x hc hx]
    split <;> omega
  · have hs : S=∅ := by
      ext x
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      intro hx
      exact h ⟨x,hx⟩
    simp [hs]

theorem triple_vertical_cap (c d e x : F) :
    ((triple c d e).filter fun p => p.1=x).card≤3 := by
  unfold triple
  rw [Finset.filter_union,Finset.filter_union]
  have h₁ := Finset.card_union_le ((graph c).filter fun p => p.1=x)
    ((graph d).filter fun p => p.1=x)
  have h₂ := Finset.card_union_le (((graph c).filter fun p => p.1=x) ∪
    ((graph d).filter fun p => p.1=x)) ((graph e).filter fun p => p.1=x)
  rw [vertical_count,vertical_count] at h₁
  rw [vertical_count] at h₂
  omega

theorem triple_slope_cap (c d e a b : F) (hc : c≠0) (hd : d≠0) (he : e≠0) :
    ((triple c d e).filter fun p => p.2-a*p.1=b).card≤6 := by
  unfold triple
  rw [Finset.filter_union,Finset.filter_union]
  have h₁ := Finset.card_union_le ((graph c).filter fun p => p.2-a*p.1=b)
    ((graph d).filter fun p => p.2-a*p.1=b)
  have h₂ := Finset.card_union_le (((graph c).filter fun p => p.2-a*p.1=b) ∪
    ((graph d).filter fun p => p.2-a*p.1=b)) ((graph e).filter fun p => p.2-a*p.1=b)
  have h₃ := graph_slope_cap c a b hc
  have h₄ := graph_slope_cap d a b hd
  have h₅ := graph_slope_cap e a b he
  omega

noncomputable def selectedTriple (c d e : F) : Finset (Point F) :=
  (triple c d e).image Sum.inl ∪ {Sum.inr none}

theorem chart_infinity (c d e : F) : (hits (selectedTriple c d e) none).card=1 := by
  have he : hits (selectedTriple c d e) none={Sum.inr none} := by
    ext p; cases p <;> simp [hits,selectedTriple,incidence,Finset.mem_image]
  rw [he]; simp

theorem chart_vertical (c d e x : F) :
    (hits (selectedTriple c d e) (some (Sum.inl x))).card=
      ((triple c d e).filter fun p => p.1=x).card+1 := by
  let V : Finset (F×F) := (triple c d e).filter (fun p => p.1=x)
  have he : hits (selectedTriple c d e) (some (Sum.inl x))=V.image Sum.inl ∪ {Sum.inr none} := by
    ext p; cases p <;> simp [hits,selectedTriple,incidence,Finset.mem_image,V]
  rw [he,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ Sum.inl_injective]
  · simp [V]
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    simp at hq

theorem chart_slope (c d e a b : F) :
    (hits (selectedTriple c d e) (some (Sum.inr (a,b)))).card=
      ((triple c d e).filter fun p => p.2-a*p.1=b).card := by
  let V : Finset (F×F) := (triple c d e).filter (fun p => p.2-a*p.1=b)
  have he : hits (selectedTriple c d e) (some (Sum.inr (a,b)))=V.image Sum.inl := by
    ext p; cases p <;> simp [hits,selectedTriple,incidence,Finset.mem_image,V]
    rintro rfl; simp
  rw [he,Finset.card_image_of_injective _ Sum.inl_injective]

/-- Cover all finite slopes with a triple, then add the one vertical
point at infinity, keeping every projective line capped at six. -/
theorem triple_cap_six (c d e : F) (hc : c≠0) (hd : d≠0) (he : e≠0)
    (h : ∀ a b, Covered3 c d e a b) :
    ∀ l : Line F, 1≤(hits (selectedTriple c d e) l).card ∧
      (hits (selectedTriple c d e) l).card≤6 := by
  intro l
  cases l with
  | none => rw [chart_infinity]; omega
  | some l =>
    cases l with
    | inl x =>
      rw [chart_vertical]
      have hh := triple_vertical_cap c d e x
      omega
    | inr ab =>
      obtain ⟨a,b⟩ := ab
      rw [chart_slope]
      refine ⟨?_,triple_slope_cap c d e a b hc hd he⟩
      obtain ⟨p,hp,hl⟩ := (cover_iff_point c d e a b).mp (h a b)
      exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hl⟩⟩

end Finite

section F13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem f13_cover_zero : ∀ b : ZMod 13, Covered3 1 2 5 0 b := by
  unfold Covered3 reading
  decide

theorem f13_cover_one : ∀ b : ZMod 13, Covered3 1 2 5 1 b := by
  unfold Covered3 reading
  decide

theorem f13_cap_six :
    ∀ l : Line (ZMod 13), 1≤(hits (selectedTriple 1 2 5) l).card ∧
      (hits (selectedTriple 1 2 5) l).card≤6 := by
  apply triple_cap_six 1 2 5 (by decide) (by decide) (by decide)
  intro a b
  by_cases ha : a=0
  · subst a; exact f13_cover_zero b
  · exact covered_scale 1 2 5 a b ha (f13_cover_one (b/a^2))
end F13

section F19
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- All 18² normalized ordered nonzero pairs, including repeated
coefficients, miss an intercept at slope one. Kernel reduction. -/
theorem normalized_miss19 : ∀ d e : ZMod 19, d≠0 → e≠0 →
    ∃ b : ZMod 19, Missed3 1 d e 1 b := by
  unfold Missed3 reading
  decide

theorem miss19 (c d e : ZMod 19) (hc : c≠0) (hd : d≠0) (he : e≠0) :
    ∃ b, Missed3 c d e 1 b := by
  obtain ⟨b,hb⟩ := normalized_miss19 (d/c) (e/c) (div_ne_zero hd hc) (div_ne_zero he hc)
  exact ⟨b/c,missed_normalize c d e b hc hb⟩

/-- With all eighteen nonzero directions missed, any infinity set
of size at most six leaves an actual affine line uncovered. -/
theorem no_three_cap_six19 (c d e : ZMod 19) (hc : c≠0) (hd : d≠0) (he : e≠0)
    (D : Finset (ZMod 19)) (hD : D.card≤6) :
    ∃ a : ZMod 19, a≠0 ∧ a∉D ∧ ∃ b, ¬∃ p∈triple c d e, p.2-a*p.1=b := by
  have ha : ∃ a : ZMod 19, a≠0 ∧ a∉D := by
    by_contra! h
    have hsub : (Finset.univ : Finset (ZMod 19)).erase 0⊆D := by
      intro x hx; exact h x (Finset.mem_erase.mp hx).1
    have hh := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card] at hh
    omega
  obtain ⟨a,ha,haD⟩ := ha
  obtain ⟨b,hb⟩ := miss19 c d e hc hd he
  refine ⟨a,ha,haD,a^2*b,?_⟩
  intro hx
  exact missed_not_covered c d e a (a^2*b) (missed_scale3 c d e a b ha hb)
    ((cover_iff_point _ _ _ _ _).mpr hx)
end F19

#print axioms missed_not_covered
#print axioms covered_scale
#print axioms missed_scale3
#print axioms missed_normalize
#print axioms triple_mem
#print axioms cover_iff_point
#print axioms graph_slope_cap
#print axioms triple_vertical_cap
#print axioms triple_slope_cap
#print axioms chart_infinity
#print axioms chart_vertical
#print axioms chart_slope
#print axioms triple_cap_six
#print axioms f13_cover_zero
#print axioms f13_cover_one
#print axioms f13_cap_six
#print axioms normalized_miss19
#print axioms miss19
#print axioms no_three_cap_six19
end Erdos1159UnrestrictedTriples
