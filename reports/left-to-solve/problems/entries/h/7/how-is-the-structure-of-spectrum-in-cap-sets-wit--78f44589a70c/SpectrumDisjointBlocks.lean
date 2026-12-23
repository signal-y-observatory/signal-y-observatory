import SpectrumDenseBlock

/-! Bateman–Katz §6.8: delete each recovered block and its negative.
A trace retains the actual source of every extraction and its original
edge multiplicity. The robust fourth-moment floor permits a new
extraction until the retained-spectrum gate fails. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumFourierMoment SpectrumDifferenceFibers SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumHeightOrbit SpectrumOrbitBudget SpectrumDenseBlock
namespace SpectrumDisjointBlocks

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def liftAddress {Q P : Finset G} (h : Q⊆P) (a : ↥Q) : ↥P := ⟨a,h a.property⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem lift_injective {Q P : Finset G} (h : Q⊆P) : Function.Injective (liftAddress h) := by
  intro a b hab
  exact Subtype.ext (congrArg (fun x : ↥P => (x:G)) hab)

def liftCollision {Q P : Finset G} (h : Q⊆P) {m : ℕ}
    (p : ↥(collisions Q m)) : ↥(collisions P m) :=
  ⟨(liftAddress h ∘ p.1.1,liftAddress h ∘ p.1.2),mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp p.property).2⟩⟩

omit [Fintype G] in
theorem lift_collision_injective {Q P : Finset G} (h : Q⊆P) (m : ℕ) :
    Function.Injective (liftCollision h (m:=m)) := by
  intro a b hab
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact lift_injective h (congrFun (congrArg (fun p : ↥(collisions P m) => p.1.1) hab) i)
  · funext i
    exact lift_injective h (congrFun (congrArg (fun p : ↥(collisions P m) => p.1.2) hab) i)

omit [Fintype G] in
theorem collision_mono {Q P : Finset G} (h : Q⊆P) (m : ℕ) :
    (collisions Q m).card≤(collisions P m).card := by
  rw [←Fintype.card_coe,←Fintype.card_coe]
  exact Fintype.card_le_of_injective (liftCollision h) (lift_collision_injective h m)

theorem multiplicity_mono {Q P : Finset G} (h : Q⊆P) (d : G) :
    SpectrumDifferenceFibers.multiplicity Q d≤SpectrumDifferenceFibers.multiplicity P d := by
  rw [←ambient_fiber_count Q,←ambient_fiber_count P]
  apply card_le_card
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h h1,h h2⟩,hd⟩

/-- The exact source, orbit, height, overlap bin, vertices and edges are
kept together. Source monotonicity is a separate checked operation. -/
structure Piece (P : Finset G) (T : ℕ) where
  source : Finset G
  source_sub : source⊆P
  initial : ℕ
  rounds : ℕ
  height : ℕ
  overlapIndex : ℕ
  initial_mem : initial∈range (bucketCount source)
  rounds_bound : rounds<T
  overlap_mem : overlapIndex∈range (bucketCount source)
  orbit : Orbit source (initial/T) initial rounds height
  terminal : terminalOverlap source (initial/T) height
  vertices : Finset G
  edges : Finset (G × G)
  vertices_sub : vertices⊆source
  edges_sub : edges⊆vertices ×ˢ vertices
  vertices_nonempty : vertices.Nonempty
  edges_nonempty : edges.Nonempty
  size_bound : (2^height)*SpectrumCommonAnchors.offDiagonal source height≤
    4*bucketCount source*B source height*vertices.card
  density_bound : (2^overlapIndex)^2*vertices.card^2≤8*(2^height)^2*edges.card
  multiplicity_bound : ∀ p∈edges, (2^overlapIndex)^2≤
    4*(2^height)*SpectrumDifferenceFibers.multiplicity source (p.1-p.2)

theorem Piece.original_edge {P : Finset G} {T : ℕ} (u : Piece P T) {p : G × G}
    (hp : p∈u.edges) : p∈P ×ˢ P ∧ (2^u.overlapIndex)^2≤
      4*(2^u.height)*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := by
  obtain ⟨h1,h2⟩ := mem_product.mp (u.edges_sub hp)
  exact ⟨mem_product.mpr ⟨u.source_sub (u.vertices_sub h1),u.source_sub (u.vertices_sub h2)⟩,
    (u.multiplicity_bound p hp).trans (Nat.mul_le_mul_left _ (multiplicity_mono u.source_sub _))⟩

def removed (W : Finset G) := W ∪ W.image Neg.neg
def remainder (Q W : Finset G) := Q \ removed W

omit [Fintype G] in
theorem remainder_subset (Q W : Finset G) : remainder Q W⊆Q := sdiff_subset

omit [Fintype G] in
theorem block_disjoint_remainder (Q W : Finset G) : Disjoint W (remainder Q W) := by
  rw [disjoint_left]
  intro a ha hrem
  exact (mem_sdiff.mp hrem).2 (mem_union_left _ ha)

omit [Fintype G] in
theorem remainder_strict (Q W : Finset G) (hW : W⊆Q) (hn : W.Nonempty) :
    remainder Q W ⊂ Q := by
  apply ssubset_iff_subset_ne.mpr
  refine ⟨remainder_subset Q W,?_⟩
  intro he
  obtain ⟨a,ha⟩ := hn
  have hrem : a∈remainder Q W := he.symm ▸ hW ha
  exact (mem_sdiff.mp hrem).2 (mem_union_left _ ha)

omit [Fintype G] in
theorem removed_card (W : Finset G) : (removed W).card≤2*W.card := by
  unfold removed
  calc
    _ ≤ W.card+(W.image Neg.neg).card := card_union_le _ _
    _ ≤ W.card+W.card := Nat.add_le_add_left card_image_le _
    _ = _ := by omega

omit [Fintype G] in
theorem remainder_charge (Q W : Finset G) :
    Q.card≤(remainder Q W).card+2*W.card := by
  have h := card_sdiff_add_card_inter Q (removed W)
  have hi : (Q∩removed W).card≤(removed W).card := card_le_card inter_subset_right
  have hr := removed_card W
  unfold remainder
  omega

/-- Each step is anchored to the actual remainder; the final gate uses
the same original size, not a new denominator after deletion. -/
inductive Trace (P : Finset G) (T : ℕ) : Finset G → List (Piece P T) → Finset G → Prop where
  | stop (Q : Finset G) (h : 5*Q.card<3*P.card) : Trace P T Q [] Q
  | step {Q R : Finset G} {us : List (Piece P T)} (u : Piece P T)
      (hs : u.source=Q) (h : 3*P.card≤5*Q.card)
      (tail : Trace P T (remainder Q u.vertices) us R) :
      Trace P T Q (u::us) R

theorem trace_stop {P : Finset G} {T : ℕ} {Q R : Finset G} {us : List (Piece P T)}
    (h : Trace P T Q us R) : 5*R.card<3*P.card := by
  induction h with
  | stop _ h => exact h
  | step _ _ _ _ ih => exact ih

theorem trace_members {P : Finset G} {T : ℕ} {Q R : Finset G} {us : List (Piece P T)}
    (h : Trace P T Q us R) : ∀ u∈us, u.vertices⊆Q := by
  induction h with
  | stop _ _ => simp
  | @step Q R us u hs hg htail ih =>
    intro v hv
    rcases List.mem_cons.mp hv with hv|hv
    · subst v
      exact hs ▸ u.vertices_sub
    · exact (ih v hv).trans (remainder_subset _ _)

theorem trace_disjoint {P : Finset G} {T : ℕ} {Q R : Finset G} {us : List (Piece P T)}
    (h : Trace P T Q us R) : us.Pairwise (fun u v => Disjoint u.vertices v.vertices) := by
  induction h with
  | stop _ _ => simp
  | @step Q R us u hs hg htail ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro v hv
    exact (block_disjoint_remainder Q u.vertices).mono_right (trace_members htail v hv)

def totalVertices {P : Finset G} {T : ℕ} (us : List (Piece P T)) : ℕ :=
  (us.map fun u => u.vertices.card).sum

theorem trace_charge {P : Finset G} {T : ℕ} {Q R : Finset G} {us : List (Piece P T)}
    (h : Trace P T Q us R) : Q.card≤R.card+2*totalVertices us := by
  induction h with
  | stop _ _ => simp [totalVertices]
  | @step Q R us u hs hg htail ih =>
    have hc := remainder_charge Q u.vertices
    simp [totalVertices] at *
    omega

theorem trace_exists (P : Finset G) (T : ℕ)
    (choose : ∀ Q⊆P, 3*P.card≤5*Q.card → ∃ u : Piece P T, u.source=Q) :
    ∀ Q⊆P, ∃ us R, Trace P T Q us R := by
  intro Q
  induction Q using Finset.strongInductionOn
  rename_i Q ih
  intro hQ
  by_cases hg : 3*P.card≤5*Q.card
  · obtain ⟨u,hu⟩ := choose Q hQ hg
    have hsub : u.vertices⊆Q := hu ▸ u.vertices_sub
    obtain ⟨us,R,H⟩ := ih (remainder Q u.vertices)
      (remainder_strict Q u.vertices hsub u.vertices_nonempty)
      ((remainder_subset Q u.vertices).trans hQ)
    exact ⟨u::us,R,Trace.step u hu hg H⟩
  · exact ⟨[],Q,Trace.stop Q (by omega)⟩

/-- Robust source assumptions are inherited on every qualifying
remainder; the original moment ceiling uses injected collision tuples. -/
theorem source_choose (P : Finset G) {n ε C D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D)
    (h4 : ∀ Q⊆P, 3*P.card≤5*Q.card →
      D^4/(4096*n^(5+5*ε))≤(E4 Q:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∀ Q⊆P, 3*P.card≤5*Q.card → ∃ u : Piece P T, u.source=Q := by
  intro Q hQ hg
  have hq : 0<Q.card := by omega
  have hQsize : (Q.card:ℝ)≤16*n^(3+3*ε) :=
    (show (Q.card:ℝ)≤P.card by exact_mod_cast card_le_card hQ).trans hP
  have h8Q : (E8 Q:ℝ)≤C*n^(15+30*ε) :=
    (show (E8 Q:ℝ)≤E8 P by exact_mod_cast collision_mono hQ 4).trans h8
  obtain ⟨j,hj,t,ht,z,k,hk,W,H,ho,hterm,hW,hH,hnW,hnH,hs,hd,hm⟩ :=
    eventual_source_block Q hT he hC hsmall hN hq hQsize hD (h4 Q hQ hg) h8Q
  exact ⟨⟨Q,hQ,j,t,z,k,hj,ht,hk,ho,hterm,W,H,hW,hH,hnW,hnH,hs,hd,hm⟩,rfl⟩

theorem robust_disjoint_blocks (P : Finset G) {n ε C D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D)
    (h4 : ∀ Q⊆P, 3*P.card≤5*Q.card →
      D^4/(4096*n^(5+5*ε))≤(E4 Q:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ us R, Trace P T P us R ∧
      us.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      P.card<5*totalVertices us ∧
      ∀ u∈us, ∀ p∈u.edges, p∈P ×ˢ P ∧ (2^u.overlapIndex)^2≤
        4*(2^u.height)*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := by
  obtain ⟨us,R,H⟩ := trace_exists P T
    (source_choose P hT he hC hsmall hN hp hP hD h4 h8) P (Subset.rfl)
  have hs := trace_stop H
  have hc := trace_charge H
  exact ⟨us,R,H,trace_disjoint H,by omega,fun u _ p hp => u.original_edge hp⟩

/-- The height is an actual band index. Deletion cannot add a band
beyond the number of bins of the original source. -/
theorem Piece.height_mem {P : Finset G} {T : ℕ} (u : Piece P T) :
    u.height∈range (bucketCount P) := by
  have h := orbit_height u.orbit
  have hi := mem_range.mp u.initial_mem
  have hm : bucketCount u.source≤bucketCount P := by
    unfold bucketCount
    exact Nat.add_le_add_right (Nat.log_mono_right (card_le_card u.source_sub)) _
  exact mem_range.mpr (by omega)

def heightGroup {P : Finset G} {T : ℕ} (us : List (Piece P T)) (j : ℕ) :=
  us.filter (fun u => u.height=j)

theorem height_group_total {P : Finset G} {T : ℕ} (us : List (Piece P T)) :
    ∑ j ∈ range (bucketCount P), totalVertices (heightGroup us j)=totalVertices us := by
  induction us with
  | nil => simp [heightGroup,totalVertices]
  | cons u us ih =>
    have he (j : ℕ) : totalVertices (heightGroup (u::us) j) =
        (if j=u.height then u.vertices.card else 0)+totalVertices (heightGroup us j) := by
      by_cases h : j=u.height
      · simp [heightGroup,totalVertices,h]
      · have h' : u.height≠j := Ne.symm h
        simp [heightGroup,totalVertices,h,h']
    simp_rw [he]
    rw [sum_add_distrib,ih]
    have hh : ∑ j ∈ range (bucketCount P), (if j=u.height then u.vertices.card else 0) =
        u.vertices.card := by simp [u.height_mem]
    rw [hh]
    rfl

theorem height_group_selection {P : Finset G} {T : ℕ} (us : List (Piece P T)) :
    ∃ j∈range (bucketCount P),
      totalVertices us≤bucketCount P*totalVertices (heightGroup us j) := by
  obtain ⟨j,hj,hm⟩ := exists_max_image (range (bucketCount P))
    (fun j => totalVertices (heightGroup us j))
    ⟨0,mem_range.mpr (by unfold bucketCount; omega)⟩
  refine ⟨j,hj,?_⟩
  rw [←height_group_total]
  calc
    _ ≤ ∑ _k ∈ range (bucketCount P), totalVertices (heightGroup us j) := sum_le_sum hm
    _ = _ := by simp

/-- A single common height keeps a definite mass of the disjoint
blocks, rather than aligning their heights by relabeling them. -/
theorem robust_common_height (P : Finset G) {n ε C D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D)
    (h4 : ∀ Q⊆P, 3*P.card≤5*Q.card →
      D^4/(4096*n^(5+5*ε))≤(E4 Q:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ us R, Trace P T P us R ∧ ∃ j∈range (bucketCount P),
      let vs := heightGroup us j
      vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      P.card<5*bucketCount P*totalVertices vs ∧
      ∀ u∈vs, u.height=j ∧
        ∀ p∈u.edges, p∈P ×ˢ P ∧ (2^u.overlapIndex)^2≤
          4*(2^j)*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := by
  obtain ⟨us,R,H,hpair,hcover,hedge⟩ :=
    robust_disjoint_blocks P hT he hC hsmall hN hp hP hD h4 h8
  obtain ⟨j,hj,hm⟩ := height_group_selection us
  refine ⟨us,R,H,j,hj,?_,?_,?_⟩
  · exact hpair.sublist List.filter_sublist
  · have hh := Nat.mul_le_mul_left 5 hm
    rw [←mul_assoc] at hh
    exact hcover.trans_le hh
  · intro u hu
    have hu' := List.mem_filter.mp hu
    have heq : u.height=j := by simpa using hu'.2
    exact ⟨heq,fun p hp => by simpa only [heq] using hedge u hu'.1 p hp⟩

#print axioms robust_common_height
#print axioms height_group_total
#print axioms height_group_selection
#print axioms collision_mono
#print axioms multiplicity_mono
#print axioms trace_exists
#print axioms trace_disjoint
#print axioms trace_charge
#print axioms robust_disjoint_blocks
end SpectrumDisjointBlocks
