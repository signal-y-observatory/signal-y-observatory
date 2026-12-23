import SpectrumBlockScale

/-! Every extracted block retains the same quantitative source bounds
when the source is a qualifying remainder. A separate induced-edge
trim preserves normalized density without inventing new edges. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDenseBlock SpectrumDisjointBlocks SpectrumBlockScale
namespace SpectrumQuantitativeTrace
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def factor (P : Finset G) (n ε : ℝ) (T : ℕ) : ℝ :=
  ((P.card:ℝ)^(1/(T:ℝ)))^2*n^((54+4*(charge T:ℝ))*ε)

def coefficient (ε C U : ℝ) : ℝ := 512*(binConstant ε)^6*16^2*U*C

def Quantitative {P : Finset G} {T : ℕ} (n ε C U : ℝ) (u : Piece P T) : Prop :=
  substantial u.source u.height u.overlapIndex (u.height-u.initial/T) ∧
  retainedConstant ε C T*n^(7-ε*(charge T:ℝ))≤(B u.source u.height:ℝ) ∧
  retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)≤
    512*(binConstant ε)^3*(2:ℝ)^u.height*(u.vertices.card:ℝ) ∧
  (retainedConstant ε C T)^4*(u.vertices.card:ℝ)^2<
    8*coefficient ε C U*(u.edges.card:ℝ)*factor P n ε T ∧
  ∀ e∈u.edges, (2:ℝ)^u.height*(retainedConstant ε C T)^4<
    4*coefficient ε C U*(SpectrumDifferenceFibers.multiplicity P (e.1-e.2):ℝ)*factor P n ε T

def liftPiece {Q P : Finset G} {T : ℕ} (hQ : Q⊆P) (u : Piece Q T) : Piece P T :=
  ⟨u.source,u.source_sub.trans hQ,u.initial,u.rounds,u.height,u.overlapIndex,
   u.initial_mem,u.rounds_bound,u.overlap_mem,u.orbit,u.terminal,
   u.vertices,u.edges,u.vertices_sub,u.edges_sub,u.vertices_nonempty,u.edges_nonempty,
   u.size_bound,u.density_bound,u.multiplicity_bound⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem factor_mono {Q P : Finset G} (hQ : Q⊆P) {n ε : ℝ} {T : ℕ}
    (hn : 0<n) : factor Q n ε T≤factor P n ε T := by
  have hcard : (Q.card:ℝ)≤P.card := by exact_mod_cast card_le_card hQ
  unfold factor
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) hcard (by positivity)) 2)
    (by positivity)

theorem lift_quantitative {Q P : Finset G} {T : ℕ} (hQ : Q⊆P) {n ε C U : ℝ}
    (hn : 0<n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (u : Piece Q T) (hu : Quantitative n ε C U u) :
    Quantitative n ε C U (liftPiece hQ u) := by
  obtain ⟨hs,hfloor,hsize,hd,hw⟩ := hu
  have hf := factor_mono hQ (ε:=ε) (T:=T) hn
  have hA := binConstant_pos he
  have hc : 0≤coefficient ε C U := by unfold coefficient; positivity
  have hfp : 0≤factor P n ε T := by unfold factor; positivity
  refine ⟨hs,hfloor,hsize,hd.trans_le (mul_le_mul_of_nonneg_left hf (by positivity)),?_⟩
  intro e hem
  have hm : (SpectrumDifferenceFibers.multiplicity Q (e.1-e.2):ℝ)≤
      SpectrumDifferenceFibers.multiplicity P (e.1-e.2) := by exact_mod_cast multiplicity_mono hQ _
  exact (hw e hem).trans_le (calc
    _ ≤ 4*coefficient ε C U*(SpectrumDifferenceFibers.multiplicity Q (e.1-e.2):ℝ)*factor P n ε T :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hfp)

theorem trace_exists_quant {P : Finset G} {T : ℕ} {good : Piece P T → Prop}
    (choose : ∀ Q⊆P, 3*P.card≤5*Q.card → ∃ u : Piece P T, u.source=Q ∧ good u) :
    ∀ Q⊆P, ∃ us R, Trace P T Q us R ∧ ∀ u∈us, good u := by
  intro Q
  induction Q using Finset.strongInductionOn
  rename_i Q ih
  intro hQ
  by_cases hg : 3*P.card≤5*Q.card
  · obtain ⟨u,hu,hgood⟩ := choose Q hQ hg
    have hsub : u.vertices⊆Q := hu ▸ u.vertices_sub
    obtain ⟨us,R,H,hall⟩ := ih (remainder Q u.vertices)
      (remainder_strict Q u.vertices hsub u.vertices_nonempty)
      ((remainder_subset Q u.vertices).trans hQ)
    refine ⟨u::us,R,Trace.step u hu hg H,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hgood
    · exact hall v hv
  · exact ⟨[],Q,Trace.stop Q (by omega),by simp⟩

theorem robust_quantitative_trace (P : Finset G) {n ε C U D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D)
    (h4 : ∀ Q⊆P, 3*P.card≤5*Q.card →
      D^4/(4096*n^(5+5*ε))≤(E4 Q:ℝ))
    (h4up : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ us R, Trace P T P us R ∧
      us.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      P.card<5*totalVertices us ∧ ∀ u∈us, Quantitative n ε C U u := by
  have hn : 1≤n := (le_max_left _ _).trans hN
  have choose : ∀ Q⊆P, 3*P.card≤5*Q.card →
      ∃ u : Piece P T, u.source=Q ∧ Quantitative n ε C U u := by
    intro Q hQ hg
    have hq : 0<Q.card := by omega
    have hQsize : (Q.card:ℝ)≤16*n^(3+3*ε) :=
      (show (Q.card:ℝ)≤P.card by exact_mod_cast card_le_card hQ).trans hP
    have h4Q : (E4 Q:ℝ)≤U*n^(7+12*ε) :=
      (show (E4 Q:ℝ)≤E4 P by exact_mod_cast collision_mono hQ 2).trans h4up
    have h8Q : (E8 Q:ℝ)≤C*n^(15+30*ε) :=
      (show (E8 Q:ℝ)≤E8 P by exact_mod_cast collision_mono hQ 4).trans h8
    obtain ⟨u,hu,hs,hfloor,hsize,hd,hw⟩ :=
      source_quantitative_block Q hT he hC hU hsmall hN hq hQsize hD (h4 Q hQ hg) h4Q h8Q
    have hgood : Quantitative n ε C U u := by
      refine ⟨hs,hfloor,hsize,?_,?_⟩
      · simpa only [coefficient,factor,mul_assoc] using hd
      · intro e hem
        simpa only [coefficient,factor,mul_assoc] using hw e hem
    exact ⟨liftPiece hQ u,hu,lift_quantitative hQ (by linarith) he hC hU u hgood⟩
  obtain ⟨us,R,H,hall⟩ := trace_exists_quant choose P (Subset.rfl)
  have hs := trace_stop H
  have hc := trace_charge H
  exact ⟨us,R,H,trace_disjoint H,by omega,hall⟩

/-- Retain one actual common height of the quantitative blocks. -/
theorem quantitative_common_height {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    {us : List (Piece P T)} {R : Finset G}
    (H : Trace P T P us R) (hq : ∀ u∈us, Quantitative n ε C U u) :
    ∃ j∈range (bucketCount P),
      let vs := heightGroup us j
      vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      P.card<5*bucketCount P*totalVertices vs ∧
      ∀ u∈vs, u.height=j ∧ Quantitative n ε C U u := by
  have hs := trace_stop H
  have hc := trace_charge H
  have hcover : P.card<5*totalVertices us := by omega
  obtain ⟨j,hj,hm⟩ := height_group_selection us
  refine ⟨j,hj,(trace_disjoint H).sublist List.filter_sublist,?_,?_⟩
  · have hh := Nat.mul_le_mul_left 5 hm
    rw [←mul_assoc] at hh
    exact hcover.trans_le hh
  · intro u hu
    have hu' := List.mem_filter.mp hu
    exact ⟨by simpa using hu'.2,hq u hu'.1⟩

section Trim
variable {V : Type*} [DecidableEq V]

def degree (H : Finset (V × V)) (a : V) : ℕ :=
  (H.filter fun e => a=e.1 ∨ a=e.2).card

def cutEdges (H : Finset (V × V)) (a : V) : Finset (V × V) :=
  H.filter fun e => ¬ (a=e.1 ∨ a=e.2)

theorem degree_sum_bound (W : Finset V) (H : Finset (V × V)) :
    ∑ a ∈ W, degree H a ≤ 2*H.card := by
  simp_rw [degree,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ e ∈ H, ((∑ a ∈ W, (if a=e.1 then 1 else 0 : ℕ))+
        (∑ a ∈ W, (if a=e.2 then 1 else 0 : ℕ))) := by
      apply sum_le_sum
      intro e he
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro a ha
      by_cases h1 : a=e.1 <;> by_cases h2 : a=e.2 <;> simp [h1,h2]
    _ ≤ ∑ _e ∈ H, (2:ℕ) := by
      apply sum_le_sum
      intro e he
      simp only [sum_ite_eq']
      split_ifs <;> omega
    _ = _ := by simp [mul_comm]

theorem small_degree (W : Finset V) (H : Finset (V × V)) (hW : W.Nonempty) :
    ∃ a∈W, W.card*degree H a≤2*H.card := by
  obtain ⟨a,ha,hmin⟩ := exists_min_image W (degree H) hW
  refine ⟨a,ha,?_⟩
  calc
    _ = ∑ _b ∈ W, degree H a := by simp
    _ ≤ ∑ b ∈ W, degree H b := sum_le_sum hmin
    _ ≤ _ := degree_sum_bound W H

def normalizedDensity (W : Finset V) (H : Finset (V × V)) : ℝ :=
  (H.card:ℝ)/((W.card:ℝ)*((W.card:ℝ)-1))

theorem one_trim (W : Finset V) (H : Finset (V × V))
    (hH : H⊆W ×ˢ W) (hW : 3≤W.card) :
    ∃ a∈W, cutEdges H a⊆(W.erase a) ×ˢ (W.erase a) ∧
      normalizedDensity W H≤normalizedDensity (W.erase a) (cutEdges H a) := by
  obtain ⟨a,ha,hdeg⟩ := small_degree W H (card_pos.mp (by omega))
  have hsub : cutEdges H a⊆(W.erase a) ×ˢ (W.erase a) := by
    intro e he
    obtain ⟨he,hn⟩ := mem_filter.mp he
    obtain ⟨h1,h2⟩ := mem_product.mp (hH he)
    have hn := not_or.mp hn
    exact mem_product.mpr ⟨mem_erase.mpr ⟨Ne.symm hn.1,h1⟩,mem_erase.mpr ⟨Ne.symm hn.2,h2⟩⟩
  refine ⟨a,ha,hsub,?_⟩
  have hsplit : degree H a+(cutEdges H a).card=H.card := by
    exact card_filter_add_card_filter_not (s:=H) (fun e => a=e.1 ∨ a=e.2)
  have hsplitR : (degree H a:ℝ)+((cutEdges H a).card:ℝ)=(H.card:ℝ) := by exact_mod_cast hsplit
  have hdegR : (W.card:ℝ)*(degree H a:ℝ)≤2*(H.card:ℝ) := by exact_mod_cast hdeg
  have hmul := congrArg (fun x : ℝ => (W.card:ℝ)*x) hsplitR
  have hmass : (H.card:ℝ)*((W.card:ℝ)-2)≤(W.card:ℝ)*((cutEdges H a).card:ℝ) := by
    nlinarith only [hdegR,hmul]
  have hWR : (3:ℝ)≤W.card := by exact_mod_cast hW
  have hcard : ((W.erase a).card:ℝ)=(W.card:ℝ)-1 := by
    rw [card_erase_of_mem ha,Nat.cast_sub (by omega : 1≤W.card)]
    norm_num
  unfold normalizedDensity
  rw [hcard]
  apply (div_le_div_iff₀ (mul_pos (by linarith : 0<(W.card:ℝ)) (by linarith : 0<(W.card:ℝ)-1))
    (mul_pos (by linarith : 0<(W.card:ℝ)-1) (by linarith : 0<(W.card:ℝ)-1-1))).mpr
  have h := mul_le_mul_of_nonneg_right hmass (by linarith : 0≤(W.card:ℝ)-1)
  convert h using 1 <;> ring

/-- Exact-cardinality trim. The density normalizer m(m−1) also admits
ordered edges with loops: a loop is lost at most once, so the bound
remains valid. No new edge or displacement can appear. -/
theorem trim_density (W : Finset V) :
    ∀ (H : Finset (V × V)), H⊆W ×ˢ W → ∀ m : ℕ, 2≤m → m≤W.card →
      ∃ W' H', W'⊆W ∧ W'.card=m ∧ H'⊆H ∧ H'⊆W' ×ˢ W' ∧
        normalizedDensity W H≤normalizedDensity W' H' := by
  induction W using Finset.strongInductionOn
  rename_i W ih
  intro H hH m hm hmW
  by_cases heq : m=W.card
  · exact ⟨W,H,Subset.rfl,heq.symm,Subset.rfl,hH,le_rfl⟩
  · have hW : 3≤W.card := by omega
    obtain ⟨a,ha,hsub,hden⟩ := one_trim W H hH hW
    have hcard : m≤(W.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨W',H',hW',hc,hH',hprod,hd⟩ :=
      ih (W.erase a) (erase_ssubset ha) (cutEdges H a) hsub m hm hcard
    exact ⟨W',H',hW'.trans (erase_subset _ _),hc,
      hH'.trans (filter_subset _ _),hprod,hden.trans hd⟩
omit [DecidableEq V] in
/-- A normalized-density trim loses at most a factor two when the
conclusion is expressed with the square of the new block size. -/
theorem trim_square_floor {W W' : Finset V} {H H' : Finset (V × V)}
    {a K : ℝ} (ha : 0≤a) (hK : 0≤K)
    (hW : 2≤W.card) (hW' : 2≤W'.card)
    (hden : normalizedDensity W H≤normalizedDensity W' H')
    (hfloor : a*(W.card:ℝ)^2<K*(H.card:ℝ)) :
    a*(W'.card:ℝ)^2<2*K*(H'.card:ℝ) := by
  have hWR : (2:ℝ)≤W.card := by exact_mod_cast hW
  have hW'R : (2:ℝ)≤W'.card := by exact_mod_cast hW'
  have hpos : 0<(W.card:ℝ)*((W.card:ℝ)-1) := mul_pos (by linarith) (by linarith)
  have hpos' : 0<(W'.card:ℝ)*((W'.card:ℝ)-1) := mul_pos (by linarith) (by linarith)
  have hfirst : a<K*normalizedDensity W H := by
    unfold normalizedDensity
    rw [←mul_div_assoc]
    apply (lt_div_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left (by nlinarith : (W.card:ℝ)*((W.card:ℝ)-1)≤(W.card:ℝ)^2) ha).trans_lt hfloor
  have hnext := hfirst.trans_le (mul_le_mul_of_nonneg_left hden hK)
  unfold normalizedDensity at hnext
  rw [←mul_div_assoc] at hnext
  have hf := (lt_div_iff₀ hpos').mp hnext
  have hh : (W'.card:ℝ)^2≤2*((W'.card:ℝ)*((W'.card:ℝ)-1)) := by
    nlinarith only [mul_nonneg (by linarith : 0≤(W'.card:ℝ)) (by linarith : 0≤(W'.card:ℝ)-2)]
  calc
    _ ≤ a*(2*((W'.card:ℝ)*((W'.card:ℝ)-1))) := mul_le_mul_of_nonneg_left hh ha
    _ = 2*(a*((W'.card:ℝ)*((W'.card:ℝ)-1))) := by ring
    _ < 2*(K*(H'.card:ℝ)) := mul_lt_mul_of_pos_left hf (by norm_num)
    _ = _ := by ring

end Trim

/-- Apply the trim to an actual piece. Its surviving edge witnesses
are unchanged and keep the original source popularity floor. -/
theorem trim_quantitative_block {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (u : Piece P T) (hu : Quantitative n ε C U u) {m : ℕ}
    (hK : 0≤8*coefficient ε C U*factor P n ε T)
    (hm : 2≤m) (hmW : m≤u.vertices.card) :
    ∃ W H, W⊆u.vertices ∧ W.card=m ∧ H⊆u.edges ∧ H⊆W ×ˢ W ∧
       normalizedDensity u.vertices u.edges≤normalizedDensity W H ∧
       (retainedConstant ε C T)^4*(W.card:ℝ)^2<16*coefficient ε C U*(H.card:ℝ)*factor P n ε T ∧
       ∀ e∈H, e∈P ×ˢ P ∧
         (2:ℝ)^u.height*(retainedConstant ε C T)^4<
         4*coefficient ε C U*(SpectrumDifferenceFibers.multiplicity P (e.1-e.2):ℝ)*factor P n ε T := by
  obtain ⟨W,H,hW,hc,hH,hprod,hden⟩ :=
    trim_density u.vertices u.edges u.edges_sub m hm hmW
  have hfloor : (retainedConstant ε C T)^4*(u.vertices.card:ℝ)^2<
      (8*coefficient ε C U*factor P n ε T)*(u.edges.card:ℝ) := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hu.2.2.2.1
  have hh := trim_square_floor (by positivity : 0≤(retainedConstant ε C T)^4) hK
    (hm.trans hmW) (by omega : 2≤W.card) hden hfloor
  refine ⟨W,H,hW,hc,hH,hprod,hden,?_,fun e he =>
    ⟨(u.original_edge (hH he)).1,hu.2.2.2.2 e (hH he)⟩⟩
  calc
    _ < _ := hh
    _ = _ := by ring

#print axioms degree_sum_bound
#print axioms one_trim
#print axioms trim_density
#print axioms trim_square_floor
#print axioms trim_quantitative_block
#print axioms factor_mono
#print axioms lift_quantitative
#print axioms trace_exists_quant
#print axioms robust_quantitative_trace
#print axioms quantitative_common_height
end SpectrumQuantitativeTrace
