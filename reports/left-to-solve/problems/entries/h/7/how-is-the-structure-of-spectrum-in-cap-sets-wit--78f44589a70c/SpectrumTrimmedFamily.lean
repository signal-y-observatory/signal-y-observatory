import SpectrumTrimmedOrbit

/-! A common-height family counts the actual trimmed edges. No parent
edge is substituted for a removed edge, and differences retain the
exact original endpoint fibers. Quantitative mass and fourth-moment
budgets use the same original spectrum. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDenseBlock SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit
namespace SpectrumTrimmedFamily
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def trimEdgeUnion {P : Finset G} {T : ℕ} {n ε C U : ℝ} :
    List (TrimmedPiece P T n ε C U) → Finset (G × G)
  | [] => ∅
  | u::us => u.edges ∪ trimEdgeUnion us

def trimEdgeCount {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U)) : ℕ :=
  (us.map fun u => u.edges.card).sum

theorem union_mem {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U)) (p : G × G) :
    p∈trimEdgeUnion us ↔ ∃ u∈us, p∈u.edges := by
  induction us with
  | nil => simp [trimEdgeUnion]
  | cons u us ih =>
    rw [trimEdgeUnion,mem_union,ih]
    constructor
    · rintro (h|⟨v,hv,hp⟩)
      · exact ⟨u,List.mem_cons_self,h⟩
      · exact ⟨v,List.mem_cons_of_mem _ hv,hp⟩
    · rintro ⟨v,hv,hp⟩
      rcases List.mem_cons.mp hv with rfl|hv
      · exact Or.inl hp
      · exact Or.inr ⟨v,hv,hp⟩

theorem union_card {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U))
    (h : us.Pairwise (fun u v => Disjoint u.vertices v.vertices)) :
    (trimEdgeUnion us).card=trimEdgeCount us := by
  induction us with
  | nil => simp [trimEdgeUnion,trimEdgeCount]
  | cons u us ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    have hd : Disjoint u.edges (trimEdgeUnion us) := by
      rw [disjoint_left]
      intro p hp hrest
      obtain ⟨v,hv,hpv⟩ := (union_mem us p).mp hrest
      exact (disjoint_left.mp (hhead v hv)) (mem_product.mp (u.edge_endpoints hp)).1
        (mem_product.mp (v.edge_endpoints hpv)).1
    rw [trimEdgeUnion,card_union_of_disjoint hd,ih htail]
    try rfl

theorem union_original {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U)) :
    trimEdgeUnion us⊆P ×ˢ P := by
  intro p hp
  obtain ⟨u,_,he⟩ := (union_mem us p).mp hp
  exact (u.popularity p he).1

theorem union_popularity {P : Finset G} {T j : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U))
    (h : ∀ u∈us, u.parent.height=j) :
    ∀ p∈trimEdgeUnion us, (2:ℝ)^j*(retainedConstant ε C T)^4<
      4*coefficient ε C U*(m P (p.1-p.2):ℝ)*factor P n ε T := by
  intro p hp
  obtain ⟨u,hu,he⟩ := (union_mem us p).mp hp
  simpa only [h u hu] using (u.popularity p he).2

/-- Sum equal-size block density over the actual list. Pairwise
disjointness makes this sum the size of the actual edge union. -/
theorem density_sum {P : Finset G} {T j : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U))
    (h : ∀ u∈us, u.vertices.card=targetSize n ε C T j) :
    (retainedConstant ε C T)^4*(us.length:ℝ)*(targetSize n ε C T j:ℝ)^2≤
      16*coefficient ε C U*(trimEdgeCount us:ℝ)*factor P n ε T := by
  induction us with
  | nil => simp [trimEdgeCount]
  | cons u us ih =>
    have hu := h u List.mem_cons_self
    have hbase : (retainedConstant ε C T)^4*(targetSize n ε C T j:ℝ)^2≤
        16*coefficient ε C U*(u.edges.card:ℝ)*factor P n ε T := by
      simpa only [hu] using u.density.le
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    change (retainedConstant ε C T)^4*((us.length+1:ℕ):ℝ)*(targetSize n ε C T j:ℝ)^2≤
      16*coefficient ε C U*((u.edges.card+trimEdgeCount us:ℕ):ℝ)*factor P n ε T
    push_cast
    nlinarith only [hbase,ht]

theorem aggregate_density {P : Finset G} {T j : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U))
    (hp : us.Pairwise (fun u v => Disjoint u.vertices v.vertices))
    (h : ∀ u∈us, u.vertices.card=targetSize n ε C T j) :
    (retainedConstant ε C T)^4*(us.length:ℝ)*(targetSize n ε C T j:ℝ)^2≤
      16*coefficient ε C U*((trimEdgeUnion us).card:ℝ)*factor P n ε T := by
  rw [union_card us hp]
  exact density_sum us h

/-- Real-valued popularity budgets and integer multiplicities share
the same fourth moment. No replacement of retained fibers by full
source fibers is made in the lower-bound count. -/
theorem fourth_budget (P S : Finset G) {L M : ℝ}
    (hL : 0≤L) (_hM : 0≤M) (hpop : ∀ d∈S, L≤M*(m P d:ℝ)) :
    L^2*(S.card:ℝ)≤M^2*(E4 P:ℝ) := by
  have henergy : (∑ d : G, (m P d:ℝ)^2)=(E4 P:ℝ) := by
    exact_mod_cast (energy_by_displacement P).symm
  calc
    _ = ∑ _d ∈ S, L^2 := by simp [mul_comm]
    _ ≤ ∑ d ∈ S, (M*(m P d:ℝ))^2 :=
      sum_le_sum fun d hd => pow_le_pow_left₀ hL (hpop d hd) 2
    _ = ∑ d ∈ S, M^2*(m P d:ℝ)^2 := by
      apply sum_congr rfl
      intro d _
      ring
    _ = M^2*(∑ d ∈ S, (m P d:ℝ)^2) := by rw [mul_sum]
    _ ≤ _ := by
      rw [←henergy]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
        (by positivity)

theorem integer_fourth_budget (P S : Finset G) (l : ℕ)
    (h : ∀ d∈S, 2^l≤m P d) :
    (2^l)^2*S.card≤E4 P := by
  change (2^l)^2*S.card≤(SpectrumFourierMoment.collisions P 2).card
  rw [energy_by_displacement]
  calc
    _ = ∑ _d ∈ S, (2^l)^2 := by simp [mul_comm]
    _ ≤ ∑ d ∈ S, m P d^2 := sum_le_sum fun d hd => Nat.pow_le_pow_left (h d hd) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- The mass after selecting a dyadic class is bounded below using
the original spectrum size and the exact common block size. -/
theorem selected_mass_floor {p J K s E F : ℕ} {a c f : ℝ}
    (ha : 0<a) (hs : 0<s) (hc : 0≤c) (hf : 0≤f)
    (hcover : p<5*J*(K*s))
    (hden : a^4*(K:ℝ)*(s:ℝ)^2≤16*c*(E:ℝ)*f)
    (hsel : E≤J*F) :
    a^4*(p:ℝ)*(s:ℝ)<80*c*f*(J:ℝ)^2*(F:ℝ) := by
  have hcoverR : (p:ℝ)<5*(J:ℝ)*((K:ℝ)*(s:ℝ)) := by exact_mod_cast hcover
  have hselR : (E:ℝ)≤(J:ℝ)*(F:ℝ) := by exact_mod_cast hsel
  have hsR : 0<(s:ℝ) := by exact_mod_cast hs
  calc
    _ = (a^4*(s:ℝ))*(p:ℝ) := by ring
    _ < (a^4*(s:ℝ))*(5*(J:ℝ)*((K:ℝ)*(s:ℝ))) :=
      mul_lt_mul_of_pos_left hcoverR (by positivity)
    _ = (5*(J:ℝ))*(a^4*(K:ℝ)*(s:ℝ)^2) := by ring
    _ ≤ (5*(J:ℝ))*(16*c*(E:ℝ)*f) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (80*c*f*(J:ℝ))*(E:ℝ) := by ring
    _ ≤ (80*c*f*(J:ℝ))*((J:ℝ)*(F:ℝ)) :=
      mul_le_mul_of_nonneg_left hselR (by positivity)
    _ = _ := by ring

/-- Exact witnesses of the selected class recover their original block
and their original directed difference. -/
theorem selected_original {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U)) (l : ℕ)
    (d : G) (hd : d∈edgeBand (trimEdgeUnion us) l) :
    ∃ u∈us, ∃ p∈u.edges,
      p∈selectedEdges (trimEdgeUnion us) l ∧ p∈P ×ˢ P ∧ p.1-p.2=d := by
  obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hd).1
  obtain ⟨u,hu,hue⟩ := (union_mem us p).mp hp
  refine ⟨u,hu,p,hue,mem_filter.mpr ⟨hp,he.symm ▸ hd⟩,?_,he⟩
  exact (u.popularity p hue).1

omit [Fintype G] in
/-- Selecting a dyadic class preserves the complete fiber at each
selected displacement, not just a representative edge. -/
theorem selected_fiber_exact (W : Finset (G × G)) (l : ℕ) (d : G)
    (hd : d∈edgeBand W l) :
    edgeFiber (selectedEdges W l) d=edgeFiber W d := by
  ext p
  simp only [selectedEdges,edgeFiber,PopularDifferenceEnergy.fiber,mem_filter]
  constructor
  · intro h
    exact ⟨h.1.1,h.2⟩
  · intro h
    exact ⟨⟨h.1,h.2.symm ▸ hd⟩,h.2⟩

theorem common_height_family {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (he : 0<ε) (hn : 0<n) (hC : 0≤C) (hU : 0≤U)
    {us : List (TrimmedPiece P T n ε C U)} {R : Finset G}
    (H : TrimTrace P T n ε C U P us R) :
    ∃ j∈range (bucketCount P), ∃ l∈range (bucketCount P),
      let vs := trimHeightGroup us j
      let W := trimEdgeUnion vs
      let F := selectedEdges W l
      let S := edgeBand W l
      let s := targetSize n ε C T j
      vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      P.card<5*bucketCount P*(vs.length*s) ∧
      2≤s ∧
      W.card=trimEdgeCount vs ∧
      W⊆P ×ˢ P ∧ F⊆W ∧
      W.card≤bucketCount P*F.card ∧
      2^l*S.card≤F.card ∧ F.card≤2^(l+1)*S.card ∧ S.Nonempty ∧
      (retainedConstant ε C T)^4*(P.card:ℝ)*(s:ℝ)<
        80*coefficient ε C U*factor P n ε T*(bucketCount P:ℝ)^2*(F.card:ℝ) ∧
      retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)≤
        1024*(binConstant ε)^3*(2:ℝ)^j*(s:ℝ) ∧
      (retainedConstant ε C T)^5*(P.card:ℝ)*n^(4-(charge T+6:ℝ)*ε)<
        81920*(binConstant ε)^3*(2:ℝ)^j*coefficient ε C U*
          factor P n ε T*(bucketCount P:ℝ)^2*(F.card:ℝ) ∧
      (2^l)^2*S.card≤E4 P ∧
      ((2:ℝ)^j*(retainedConstant ε C T)^4)^2*(S.card:ℝ)≤
        (4*coefficient ε C U*factor P n ε T)^2*(E4 P:ℝ) ∧
      ∀ d∈S, 2^l≤(edgeFiber W d).card ∧
        (edgeFiber W d).card≤m P d ∧
        (2:ℝ)^j*(retainedConstant ε C T)^4<
          4*coefficient ε C U*(m P d:ℝ)*factor P n ε T := by
  obtain ⟨j,hj,hpair,hcover,hkeys⟩ := trimmed_common_height H
  let vs := trimHeightGroup us j
  let W := trimEdgeUnion vs
  let s := targetSize n ε C T j
  have hvs : vs≠[] := by
    intro heq
    change P.card<5*bucketCount P*(vs.length*s) at hcover
    rw [heq] at hcover
    simp at hcover
  obtain ⟨u,hu⟩ : ∃ u, u∈vs := by
    cases h : vs with
    | nil => exact False.elim (hvs h)
    | cons a t => exact ⟨a,by simp⟩
  have hs : 2≤s := by
    have hkey := hkeys u hu
    change 2≤targetSize n ε C T j
    rw [←hkey.2]
    exact u.size_two
  have hden := aggregate_density vs hpair (fun u hu => (hkeys u hu).2)
  have hW := union_original vs
  obtain ⟨l,hl,hMass,hLower,hUpper,hF,hdf⟩ := common_family P W hW
  let F := selectedEdges W l
  let S := edgeBand W l
  have ha := retained_pos (ε:=ε) (C:=C) (T:=T) he
  have hA := binConstant_pos he
  have hc : 0≤coefficient ε C U := by unfold coefficient; positivity
  have hf : 0≤factor P n ε T := by unfold factor; positivity
  have hfloor := selected_mass_floor ha (by omega : 0<s) hc hf hcover hden hMass
  have hsize : retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)≤
      1024*(binConstant ε)^3*(2:ℝ)^j*(s:ℝ) := by
    have hkey := hkeys u hu
    simpa only [hkey.1,hkey.2] using u.mass_floor he
  have hscaled : (retainedConstant ε C T)^5*(P.card:ℝ)*n^(4-(charge T+6:ℝ)*ε)<
      81920*(binConstant ε)^3*(2:ℝ)^j*coefficient ε C U*
        factor P n ε T*(bucketCount P:ℝ)^2*(F.card:ℝ) := by
    calc
      _ = ((retainedConstant ε C T)^4*(P.card:ℝ))*
          (retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)) := by ring
      _ ≤ ((retainedConstant ε C T)^4*(P.card:ℝ))*
          (1024*(binConstant ε)^3*(2:ℝ)^j*(s:ℝ)) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = (1024*(binConstant ε)^3*(2:ℝ)^j)*
          ((retainedConstant ε C T)^4*(P.card:ℝ)*(s:ℝ)) := by ring
      _ < (1024*(binConstant ε)^3*(2:ℝ)^j)*
          (80*coefficient ε C U*factor P n ε T*(bucketCount P:ℝ)^2*(F.card:ℝ)) :=
        mul_lt_mul_of_pos_left hfloor (by positivity)
      _ = _ := by ring
  have hS : S.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hz' : S.card=0 := by omega
    change F.card≤2^(l+1)*S.card at hUpper
    rw [hz',mul_zero] at hUpper
    have hFzero : F.card=0 := by omega
    change (retainedConstant ε C T)^4*(P.card:ℝ)*(s:ℝ)<
      80*coefficient ε C U*factor P n ε T*(bucketCount P:ℝ)^2*(F.card:ℝ) at hfloor
    rw [hFzero,Nat.cast_zero,mul_zero] at hfloor
    exact (not_lt_of_ge (by positivity : 0≤(retainedConstant ε C T)^4*(P.card:ℝ)*(s:ℝ))) hfloor
  have hpop := union_popularity vs (fun u hu => (hkeys u hu).1)
  have hpopD : ∀ d∈S, (2:ℝ)^j*(retainedConstant ε C T)^4<
        4*coefficient ε C U*(m P d:ℝ)*factor P n ε T := by
    intro d hd
    obtain ⟨p,hp,heq⟩ := mem_image.mp (mem_filter.mp hd).1
    have h := hpop p hp
    change p.1-p.2=d at heq
    rwa [heq] at h
  have hbudget : ((2:ℝ)^j*(retainedConstant ε C T)^4)^2*(S.card:ℝ)≤
        (4*coefficient ε C U*factor P n ε T)^2*(E4 P:ℝ) :=
    fourth_budget P S (by positivity) (by positivity) (by
      intro d hd
      simpa only [mul_assoc,mul_left_comm,mul_comm] using (hpopD d hd).le)
  exact ⟨j,hj,l,hl,hpair,hcover,hs,union_card vs hpair,hW,hF,hMass,hLower,hUpper,hS,hfloor,hsize,hscaled,
    integer_fourth_budget P S l (fun d hd => (hdf d hd).1.trans (hdf d hd).2),
    hbudget,fun d hd => ⟨(hdf d hd).1,(hdf d hd).2,hpopD d hd⟩⟩

#print axioms union_mem
#print axioms union_card
#print axioms union_original
#print axioms density_sum
#print axioms aggregate_density
#print axioms fourth_budget
#print axioms integer_fourth_budget
#print axioms selected_mass_floor
#print axioms selected_original
#print axioms selected_fiber_exact
#print axioms common_height_family
end SpectrumTrimmedFamily
