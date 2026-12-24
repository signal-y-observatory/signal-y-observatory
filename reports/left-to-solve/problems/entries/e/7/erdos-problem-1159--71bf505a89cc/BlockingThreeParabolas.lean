import BlockingTranslateBudget

/-! Change leading coefficients, not vertical offsets. In a finite
field of characteristic two, three coefficients c,d,c+d give a
uniform cap-six construction in the ordinary projective field chart.
No assertion is made about odd characteristic or arbitrary planes. -/
namespace Erdos1159ThreeParabolas
open scoped Classical
open Finset Erdos1159ParabolaFibers Erdos1159TranslateBudget
variable {F : Type*} [Field F] [CharP F 2] [Fintype F]

def reading (c a x : F) : F := c*x^2-a*x

omit [CharP F 2] [Fintype F] in
theorem factor_read (c a x : F) (hc : c≠0) :
    reading c a x=c*Erdos1159ParabolaFibers.read (a/c) x := by
  unfold reading Erdos1159ParabolaFibers.read
  field_simp [hc]

omit [CharP F 2] [Fintype F] in
theorem scale_read (c a u : F) (hc : c≠0) :
    reading c a ((a/c)*u)=(a^2/c)*Erdos1159ParabolaFibers.read 1 u := by
  unfold reading Erdos1159ParabolaFibers.read
  field_simp [hc]

omit [CharP F 2] in
theorem intercept_iff (c a b : F) (hc : c≠0) (ha : a≠0) :
    (∃ x, reading c a x=b) ↔ c*b/a^2∈H := by
  rw [mem_H]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨c*x/a,?_⟩
    have he : (a/c)*(c*x/a)=x := by field_simp [hc,ha]
    have h := scale_read c a (c*x/a) hc
    rw [he,hx] at h
    apply (eq_div_iff (pow_ne_zero 2 ha)).mpr
    rw [h]
    field_simp [hc]
  · rintro ⟨u,hu⟩
    refine ⟨(a/c)*u,?_⟩
    rw [scale_read c a u hc,hu]
    field_simp [hc,ha]

theorem horizontal_full (c b : F) (hc : c≠0) :
    ∃ x, reading c 0 x=b := by
  have h : b/c∈intercepts (0:F) 0 := by
    rw [zero_slope_full]; exact Finset.mem_univ _
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
  refine ⟨x,?_⟩
  rw [factor_read c 0 x hc,zero_div]
  have he : Erdos1159ParabolaFibers.read 0 x=b/c := by simpa using hx
  rw [he]
  field_simp [hc]

/-- Three coefficient readings cannot all miss the same intercept:
two points outside the additive half-field have difference inside. -/
theorem three_cover (c d a b : F) (hc : c≠0) (hd : d≠0) (hcd : c+d≠0) :
    (∃ x, reading c a x=b) ∨ (∃ x, reading d a x=b) ∨
      (∃ x, reading (c+d) a x=b) := by
  by_cases ha : a=0
  · subst a; exact Or.inl (horizontal_full c b hc)
  rw [intercept_iff c a b hc ha,intercept_iff d a b hd ha,
    intercept_iff (c+d) a b hcd ha]
  by_cases h1 : c*b/a^2∈H
  · exact Or.inl h1
  by_cases h2 : d*b/a^2∈H
  · exact Or.inr (Or.inl h2)
  right; right
  have h := same_bit_diff (c*b/a^2) (d*b/a^2) (iff_of_false h1 h2)
  have he : d*b/a^2-c*b/a^2=(c+d)*b/a^2 := by
    linear_combination -(self_add_zero (c*b/a^2))
  rwa [he] at h

noncomputable def graph (c : F) : Finset (F×F) :=
  Finset.univ.image (fun x => (x,c*x^2))

noncomputable def family (c d : F) : Finset (F×F) :=
  graph c ∪ graph d ∪ graph (c+d)

omit [CharP F 2] in
theorem graph_mem (c : F) (p : F×F) : p∈graph c ↔ p.2=c*p.1^2 := by
  constructor
  · intro hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    rfl
  · intro hp
    exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl hp.symm⟩

omit [CharP F 2] in
theorem vertical_count (c x : F) :
    ((graph c).filter fun p => p.1=x).card=1 := by
  have he : ((graph c).filter fun p => p.1=x)={(x,c*x^2)} := by
    ext p
    simp only [Finset.mem_filter,graph_mem,Finset.mem_singleton]
    constructor
    · rintro ⟨hp,hx⟩
      exact Prod.ext hx (by rw [hp,hx])
    · rintro rfl; simp
  rw [he]; simp

/-- Each occupied finite-slope line recovers at most two actual
points of each individual graph. -/
theorem slope_count (c a b : F) (hc : c≠0) :
    ((graph c).filter fun p => p.2-a*p.1=b).card≤2 := by
  let S : Finset F := Finset.univ.filter (fun x => reading c a x=b)
  have he : ((graph c).filter fun p => p.2-a*p.1=b)=
      S.image (fun x => (x,c*x^2)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hg,hl⟩ := Finset.mem_filter.mp hp
      have h := (graph_mem c p).mp hg
      refine Finset.mem_image.mpr ⟨p.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        Prod.ext rfl h.symm⟩
      unfold reading; rw [←h]; exact hl
    · intro hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨(graph_mem _ _).mpr rfl,(Finset.mem_filter.mp hx).2⟩
  rw [he,Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  have hs : S=Finset.univ.filter (fun x => Erdos1159ParabolaFibers.read (a/c) x+0=b/c) := by
    ext x
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,add_zero,factor_read _ _ _ hc]
    constructor
    · intro h
      exact (eq_div_iff hc).mpr (by simpa [mul_comm] using h)
    · intro h
      have h' := (eq_div_iff hc).mp h
      simpa [mul_comm] using h'
  rw [hs]
  by_cases h : ∃ x, Erdos1159ParabolaFibers.read (a/c) x+0=b/c
  · obtain ⟨x,hx⟩ := h
    rw [exact_fiber (a/c) 0 (b/c) x hx]
    exact (Finset.card_insert_le _ _).trans (by simp)
  · have hzero : (Finset.univ.filter (fun x => Erdos1159ParabolaFibers.read (a/c) x+0=b/c):Finset F)=∅ := by
      ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      intro hx; exact h ⟨x,hx⟩
    rw [hzero]; simp

omit [CharP F 2] in
theorem family_vertical_cap (c d x : F) :
    ((family c d).filter fun p => p.1=x).card≤3 := by
  unfold family
  rw [Finset.filter_union,Finset.filter_union]
  have h₁ := Finset.card_union_le ((graph c).filter fun p => p.1=x)
    ((graph d).filter fun p => p.1=x)
  have h₂ := Finset.card_union_le (((graph c).filter fun p => p.1=x) ∪
    ((graph d).filter fun p => p.1=x)) ((graph (c+d)).filter fun p => p.1=x)
  rw [vertical_count,vertical_count] at h₁
  rw [vertical_count] at h₂
  omega

theorem family_slope_cap (c d a b : F) (hc : c≠0) (hd : d≠0) (hcd : c+d≠0) :
    ((family c d).filter fun p => p.2-a*p.1=b).card≤6 := by
  unfold family
  rw [Finset.filter_union,Finset.filter_union]
  have h₁ := Finset.card_union_le ((graph c).filter fun p => p.2-a*p.1=b)
    ((graph d).filter fun p => p.2-a*p.1=b)
  have h₂ := Finset.card_union_le (((graph c).filter fun p => p.2-a*p.1=b) ∪
    ((graph d).filter fun p => p.2-a*p.1=b)) ((graph (c+d)).filter fun p => p.2-a*p.1=b)
  have h₃ := slope_count c a b hc
  have h₄ := slope_count d a b hd
  have h₅ := slope_count (c+d) a b hcd
  omega

theorem family_slope_nonempty (c d a b : F) (hc : c≠0) (hd : d≠0) (hcd : c+d≠0) :
    1≤((family c d).filter fun p => p.2-a*p.1=b).card := by
  apply Finset.card_pos.mpr
  rcases three_cover c d a b hc hd hcd with ⟨x,hx⟩|⟨x,hx⟩|⟨x,hx⟩
  · exact ⟨(x,c*x^2),Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      ((graph_mem _ _).mpr rfl)),hx⟩⟩
  · exact ⟨(x,d*x^2),Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      ((graph_mem _ _).mpr rfl)),hx⟩⟩
  · exact ⟨(x,(c+d)*x^2),Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      ((graph_mem _ _).mpr rfl),hx⟩⟩

/-- Standard field chart: affine points or direction points.
The latter are none (vertical) or some a (finite slope).
A line is infinity, vertical x, or finite slope/intercept (a,b). -/
abbrev Point (F : Type*) := (F×F) ⊕ Option F
abbrev Line (F : Type*) := Option (F ⊕ (F×F))

def incidence (p : Point F) (l : Line F) : Prop :=
  match l,p with
  | none, Sum.inl _ => False
  | none, Sum.inr _ => True
  | some (Sum.inl x), Sum.inl p => p.1=x
  | some (Sum.inl _), Sum.inr d => d=none
  | some (Sum.inr (a,b)), Sum.inl p => p.2-a*p.1=b
  | some (Sum.inr (a,_)), Sum.inr d => d=some a

noncomputable def selected (c d : F) : Finset (Point F) :=
  (family c d).image Sum.inl ∪ {Sum.inr none}

noncomputable def hits (S : Finset (Point F)) (l : Line F) : Finset (Point F) :=
  S.filter (fun p => incidence p l)

omit [CharP F 2] in
theorem infinity_hits (c d : F) : (hits (selected c d) none).card=1 := by
  have he : hits (selected c d) none={Sum.inr none} := by
    ext p; cases p <;> simp [hits,selected,incidence,Finset.mem_image]
  rw [he]; simp

omit [CharP F 2] in
theorem vertical_hits (c d x : F) :
    (hits (selected c d) (some (Sum.inl x))).card=
      ((family c d).filter fun p => p.1=x).card+1 := by
  let V : Finset (F×F) := (family c d).filter (fun p => p.1=x)
  have he : hits (selected c d) (some (Sum.inl x))=V.image Sum.inl ∪ {Sum.inr none} := by
    ext p; cases p <;> simp [hits,selected,incidence,Finset.mem_image,V]
  rw [he,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ Sum.inl_injective]
  · simp [V]
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    simp at hq

omit [CharP F 2] in
theorem slope_hits (c d a b : F) :
    (hits (selected c d) (some (Sum.inr (a,b)))).card=
      ((family c d).filter fun p => p.2-a*p.1=b).card := by
  let V : Finset (F×F) := (family c d).filter (fun p => p.2-a*p.1=b)
  have he : hits (selected c d) (some (Sum.inr (a,b)))=V.image Sum.inl := by
    ext p; cases p <;> simp [hits,selected,incidence,Finset.mem_image,V]
    rintro rfl; simp
  rw [he,Finset.card_image_of_injective _ Sum.inl_injective]

/-- One selected vertical direction covers the infinity line and
adds one point to each vertical line. All finite slopes are already
covered by the three affine graphs and remain capped at six. -/
theorem cap_six_chart (c d : F) (hc : c≠0) (hd : d≠0) (hcd : c+d≠0) :
    ∀ l : Line F, 1≤(hits (selected c d) l).card ∧ (hits (selected c d) l).card≤6 := by
  intro l
  cases l with
  | none => rw [infinity_hits]; omega
  | some l =>
    cases l with
    | inl x =>
      rw [vertical_hits]
      have h := family_vertical_cap c d x
      omega
    | inr ab =>
      obtain ⟨a,b⟩ := ab
      rw [slope_hits]
      exact ⟨family_slope_nonempty c d a b hc hd hcd,family_slope_cap c d a b hc hd hcd⟩

theorem exists_cap_six (hq : 2<Fintype.card F) :
    ∃ S : Finset (Point F), ∀ l : Line F,
      1≤(hits S l).card ∧ (hits S l).card≤6 := by
  have hex : ∃ d : F,d≠0 ∧ d≠1 := by
    by_contra! h
    have he : (Finset.univ:Finset F)={0,1} := by
      ext x; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      by_cases hx : x=0
      · exact Or.inl hx
      · exact Or.inr (h x hx)
    have hh := congrArg Finset.card he
    simp [zero_ne_one] at hh
    omega
  obtain ⟨d,hd,hd1⟩ := hex
  have hcd : (1:F)+d≠0 := by
    intro h
    apply hd1
    linear_combination h-self_add_zero (1:F)
  exact ⟨selected 1 d,cap_six_chart 1 d one_ne_zero hd hcd⟩

/-- The two-element field needs no three-coefficient choice: the
complete vertical line x=0 covers every projective line. -/
noncomputable def smallSelected : Finset (Point F) :=
  (Finset.univ.image (fun y : F => Sum.inl (0,y))) ∪ {Sum.inr none}

omit [CharP F 2] in
theorem small_field_cap (hq : Fintype.card F≤2) :
    ∀ l : Line F, 1≤(hits (smallSelected : Finset (Point F)) l).card ∧
      (hits (smallSelected : Finset (Point F)) l).card≤6 := by
  intro l
  cases l with
  | none =>
    have he : hits (smallSelected : Finset (Point F)) none={Sum.inr none} := by
      ext p; cases p <;> simp [hits,smallSelected,incidence,Finset.mem_image]
    rw [he,Finset.card_singleton]; omega
  | some l =>
    cases l with
    | inl x =>
      by_cases hx : x=0
      · subst x
        have he : hits (smallSelected : Finset (Point F)) (some (Sum.inl 0))=smallSelected := by
          ext p
          cases p with
          | inl p =>
            obtain ⟨x,y⟩ := p
            simp [hits,smallSelected,incidence,Finset.mem_image,eq_comm]
          | inr d => cases d <;> simp [hits,smallSelected,incidence,Finset.mem_image]
        rw [he]
        have hc : (smallSelected : Finset (Point F)).card=Fintype.card F+1 := by
          unfold smallSelected
          rw [Finset.card_union_of_disjoint,Finset.card_image_of_injective,Finset.card_univ,Finset.card_singleton]
          · intro a b h
            exact congrArg Prod.snd (Sum.inl.inj h)
          · apply Finset.disjoint_left.mpr
            intro p hp hq
            obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hp
            simp at hq
        rw [hc]; omega
      · have he : hits (smallSelected : Finset (Point F)) (some (Sum.inl x))={Sum.inr none} := by
          ext p
          cases p with
          | inl p =>
            obtain ⟨y,z⟩ := p
            simp [hits,smallSelected,incidence,Finset.mem_image]
            intro hy hz
            exact hx (hz.symm.trans hy.symm)
          | inr d => cases d <;> simp [hits,smallSelected,incidence,Finset.mem_image]
        rw [he,Finset.card_singleton]; omega
    | inr ab =>
      obtain ⟨a,b⟩ := ab
      have he : hits (smallSelected : Finset (Point F)) (some (Sum.inr (a,b)))={Sum.inl (0,b)} := by
        ext p
        cases p with
        | inl p =>
          obtain ⟨x,y⟩ := p
          constructor
          · intro hp
            obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
            have hx : x=0 := by
              rcases Finset.mem_union.mp hp with hp|hp
              · obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hp
                exact (congrArg Prod.fst (Sum.inl.inj hz)).symm
              · simp at hp
            subst x
            change y-a*0=b at hl
            simp at hl
            subst y
            exact Finset.mem_singleton_self _
          · intro hp
            have h : (Sum.inl (x,y):Point F)=Sum.inl (0,b) := Finset.mem_singleton.mp hp
            have hxy := Sum.inl.inj h
            have hx : x=0 := congrArg Prod.fst hxy
            have hy : y=b := congrArg Prod.snd hxy
            subst x; subst y
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩),?_⟩
            simp [incidence]
        | inr d => cases d <;> simp [hits,smallSelected,incidence,Finset.mem_image]
      rw [he,Finset.card_singleton]; omega

theorem all_binary_fields_cap_six :
    ∃ S : Finset (Point F), ∀ l : Line F,
      1≤(hits S l).card ∧ (hits S l).card≤6 := by
  by_cases hq : 2<Fintype.card F
  · exact exists_cap_six hq
  · exact ⟨smallSelected,small_field_cap (by omega)⟩

#print axioms small_field_cap
#print axioms all_binary_fields_cap_six
#print axioms factor_read
#print axioms scale_read
#print axioms intercept_iff
#print axioms horizontal_full
#print axioms three_cover
#print axioms graph_mem
#print axioms vertical_count
#print axioms slope_count
#print axioms family_vertical_cap
#print axioms family_slope_cap
#print axioms family_slope_nonempty
#print axioms infinity_hits
#print axioms vertical_hits
#print axioms slope_hits
#print axioms cap_six_chart
#print axioms exists_cap_six
end Erdos1159ThreeParabolas
