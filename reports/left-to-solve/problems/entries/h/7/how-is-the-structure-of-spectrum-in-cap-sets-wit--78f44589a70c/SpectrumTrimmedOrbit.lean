import SpectrumQuantitativeTrace

/-! In the robust extraction orbit, delete the actual trimmed block, not
its larger parent. Each trimmed block retains the parent orbit, original
edge witnesses, and a single integer size attached to its actual height. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDenseBlock SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumQuantitativeTrace
namespace SpectrumTrimmedOrbit
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def targetReal (n ε C : ℝ) (T j : ℕ) : ℝ :=
  retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε) /
    (512*(binConstant ε)^3*(2:ℝ)^j)

def targetSize (n ε C : ℝ) (T j : ℕ) : ℕ :=
  ⌊targetReal n ε C T j⌋₊

theorem target_le_block {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (he : 0<ε) (u : Piece P T) (hu : Quantitative n ε C U u) :
    targetSize n ε C T u.height≤u.vertices.card := by
  have hA := binConstant_pos he
  have hd : 0<512*(binConstant ε)^3*(2:ℝ)^u.height := by positivity
  have h : targetReal n ε C T u.height≤(u.vertices.card:ℝ) := by
    unfold targetReal
    apply (div_le_iff₀ hd).mpr
    simpa only [mul_comm ((u.vertices.card:ℝ))] using hu.2.2.1
  unfold targetSize
  exact Nat.floor_le_of_le h

theorem target_two {n ε C : ℝ} {T j : ℕ}
    (h : 2≤targetReal n ε C T j) : 2≤targetSize n ε C T j := by
  unfold targetSize
  apply Nat.le_floor
  exact_mod_cast h

theorem target_rounded {n ε C : ℝ} {T j : ℕ}
    (h : 2≤targetReal n ε C T j) :
    targetReal n ε C T j≤2*(targetSize n ε C T j:ℝ) := by
  have hm : (2:ℝ)≤(targetSize n ε C T j:ℝ) := by exact_mod_cast target_two h
  have hf := Nat.lt_floor_add_one (targetReal n ε C T j)
  change targetReal n ε C T j < (targetSize n ε C T j:ℝ)+1 at hf
  linarith

def trimThreshold (ε C : ℝ) (T : ℕ) : ℝ :=
  max 1 ((16384*(binConstant ε)^3 / retainedConstant ε C T)^4)

/-- The finite height horizon leaves a positive exponent for rounding.
An explicit dimension threshold therefore supplies the common margin. -/
theorem trim_dimension_margin {n ε C : ℝ} {T : ℕ}
    (he : 0<ε) (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : trimThreshold ε C T≤n) :
    16384*(binConstant ε)^3≤
      retainedConstant ε C T*n^(1-(charge T+9:ℝ)*ε) := by
  have hA := binConstant_pos he
  have ha : 0<retainedConstant ε C T := retained_pos he
  have hn : 1≤n := (le_max_left _ _).trans hN
  have hc : 0≤(charge T:ℝ) := by positivity
  have hpen : (penalty T:ℝ)=(charge T:ℝ)+7 := by
    unfold penalty charge
    push_cast
    ring
  rw [hpen] at hsmall
  have hrel : (charge T:ℝ)+9≤(3/2)*((charge T:ℝ)+7) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hrel he.le
  have hExp : (1/4:ℝ)≤1-(charge T+9:ℝ)*ε := by nlinarith
  let K := 16384*(binConstant ε)^3 / retainedConstant ε C T
  have hK : 0≤K := by dsimp [K]; positivity
  have hn4 : K^4≤n := (le_max_right _ _).trans hN
  have hroot := Real.rpow_le_rpow (pow_nonneg hK 4) hn4 (by norm_num : 0≤(1/4:ℝ))
  rw [←Real.rpow_natCast,←Real.rpow_mul hK] at hroot
  norm_num at hroot
  have hscale := Real.rpow_le_rpow_of_exponent_le hn hExp
  have h := (div_le_iff₀ ha).mp (show K≤n^(1-(charge T+9:ℝ)*ε) from hroot.trans hscale)
  simpa only [mul_comm (n^(1-(charge T+9:ℝ)*ε))] using h

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- One dimension-scale margin suffices for all actual height bins.
The upper bound on the original spectrum controls every denominator. -/
theorem uniform_target_two (P : Finset G) {n ε C : ℝ} {T : ℕ}
    (hn : 0<n) (he : 0<ε) (hp : 0<P.card)
    (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hmargin : 16384*(binConstant ε)^3≤
      retainedConstant ε C T*n^(1-(charge T+9:ℝ)*ε)) :
    ∀ j∈range (bucketCount P), 2≤targetReal n ε C T j := by
  intro j hj
  have hA := binConstant_pos he
  have hj' : j≤Nat.log 2 P.card := by
    have h := mem_range.mp hj
    unfold bucketCount at h
    omega
  have hnat : (2:ℕ)^j≤P.card :=
    (Nat.pow_le_pow_right (by decide) hj').trans (Nat.pow_log_le_self 2 (Nat.ne_of_gt hp))
  have hpow : (2:ℝ)^j≤16*n^(3+3*ε) :=
    (show (2:ℝ)^j≤P.card by exact_mod_cast hnat).trans hP
  have hsplit : n^(4-(charge T+6:ℝ)*ε)=
      n^(1-(charge T+9:ℝ)*ε)*n^(3+3*ε) := by
    rw [←Real.rpow_add hn]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_right hmargin (by positivity : 0≤n^(3+3*ε))
  have hb := mul_le_mul_of_nonneg_left hpow (by positivity : 0≤1024*(binConstant ε)^3)
  unfold targetReal
  apply (le_div_iff₀ (by positivity : 0<512*(binConstant ε)^3*(2:ℝ)^j)).mpr
  rw [hsplit]
  calc
    _ = (1024*(binConstant ε)^3)*(2:ℝ)^j := by ring
    _ ≤ (1024*(binConstant ε)^3)*(16*n^(3+3*ε)) := hb
    _ = (16384*(binConstant ε)^3)*n^(3+3*ε) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using hmul

/-- A size-controlled piece preserves the original parent and all edge
addresses. Its actual vertices, not the parent's, determine deletion. -/
structure TrimmedPiece (P : Finset G) (T : ℕ) (n ε C U : ℝ) where
  parent : Piece P T
  quantitative : Quantitative n ε C U parent
  vertices : Finset G
  edges : Finset (G × G)
  vertices_sub : vertices⊆parent.vertices
  size_eq : vertices.card=targetSize n ε C T parent.height
  size_two : 2≤vertices.card
  edges_sub : edges⊆parent.edges
  edge_endpoints : edges⊆vertices ×ˢ vertices
  normalized : normalizedDensity parent.vertices parent.edges≤normalizedDensity vertices edges
  density : (retainedConstant ε C T)^4*(vertices.card:ℝ)^2<
    16*coefficient ε C U*(edges.card:ℝ)*factor P n ε T
  popularity : ∀ e∈edges, e∈P ×ˢ P ∧
    (2:ℝ)^parent.height*(retainedConstant ε C T)^4<
      4*coefficient ε C U*(SpectrumDifferenceFibers.multiplicity P (e.1-e.2):ℝ)*factor P n ε T

theorem TrimmedPiece.vertices_source {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (u : TrimmedPiece P T n ε C U) : u.vertices⊆u.parent.source :=
  u.vertices_sub.trans u.parent.vertices_sub

theorem TrimmedPiece.nonempty {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (u : TrimmedPiece P T n ε C U) : u.vertices.Nonempty :=
  card_pos.mp (by have := u.size_two; omega)

/-- The actual trimmed vertices still satisfy the source mass
floor, with a factor two for integer rounding. -/
theorem TrimmedPiece.mass_floor {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (he : 0<ε) (u : TrimmedPiece P T n ε C U) :
    retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)≤
      1024*(binConstant ε)^3*(2:ℝ)^u.parent.height*(u.vertices.card:ℝ) := by
  have hA := binConstant_pos he
  have hm : 2≤targetSize n ε C T u.parent.height := u.size_eq ▸ u.size_two
  have hl : 2≤targetReal n ε C T u.parent.height := by
    unfold targetSize at hm
    have h := (Nat.le_floor_iff' (by decide : (2:ℕ)≠0)).mp hm
    exact_mod_cast h
  have h := target_rounded hl
  rw [←u.size_eq] at h
  unfold targetReal at h
  have hh := (div_le_iff₀ (by positivity :
    0<512*(binConstant ε)^3*(2:ℝ)^u.parent.height)).mp h
  calc
    _ ≤ _ := hh
    _ = _ := by ring

theorem trim_piece {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (he : 0<ε) (hK : 0≤8*coefficient ε C U*factor P n ε T)
    (u : Piece P T) (hu : Quantitative n ε C U u)
    (hl : 2≤targetReal n ε C T u.height) :
    ∃ v : TrimmedPiece P T n ε C U, v.parent=u := by
  have hm := target_two hl
  obtain ⟨W,H,hW,hc,hH,hept,hd,hfloor,hpop⟩ :=
    trim_quantitative_block u hu hK hm (target_le_block he u hu)
  exact ⟨⟨u,hu,W,H,hW,hc,by omega,hH,hept,hd,hfloor,hpop⟩,rfl⟩

inductive TrimTrace (P : Finset G) (T : ℕ) (n ε C U : ℝ) :
    Finset G → List (TrimmedPiece P T n ε C U) → Finset G → Prop where
  | stop (Q : Finset G) (h : 5*Q.card<3*P.card) : TrimTrace P T n ε C U Q [] Q
  | step {Q R : Finset G} {us : List (TrimmedPiece P T n ε C U)}
      (u : TrimmedPiece P T n ε C U) (hs : u.parent.source=Q)
      (h : 3*P.card≤5*Q.card)
      (tail : TrimTrace P T n ε C U (remainder Q u.vertices) us R) :
      TrimTrace P T n ε C U Q (u::us) R

def trimMass {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U)) : ℕ :=
  (us.map fun u => u.vertices.card).sum

theorem trim_trace_stop {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    {Q R : Finset G} {us : List (TrimmedPiece P T n ε C U)}
    (h : TrimTrace P T n ε C U Q us R) : 5*R.card<3*P.card := by
  induction h with
  | stop _ h => exact h
  | step _ _ _ _ ih => exact ih

theorem trim_trace_members {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    {Q R : Finset G} {us : List (TrimmedPiece P T n ε C U)}
    (h : TrimTrace P T n ε C U Q us R) : ∀ u∈us, u.vertices⊆Q := by
  induction h with
  | stop _ _ => simp
  | @step Q R us u hs hg htail ih =>
    intro v hv
    rcases List.mem_cons.mp hv with hv|hv
    · subst v
      exact hs ▸ u.vertices_source
    · exact (ih v hv).trans (remainder_subset _ _)

/-- Exact recovery: a point leaves the original remainder only if it
belongs to a selected trimmed block or its negative, not merely to a
larger parent. -/
theorem trim_trace_recovery {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    {Q R : Finset G} {us : List (TrimmedPiece P T n ε C U)}
    (h : TrimTrace P T n ε C U Q us R) (a : G) :
    a∈R ↔ a∈Q ∧ ∀ u∈us, a∉removed u.vertices := by
  induction h with
  | stop _ _ => simp
  | @step Q R us u hs hg htail ih =>
    rw [ih, remainder, mem_sdiff]
    constructor
    · intro hh
      refine ⟨hh.1.1,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact hh.1.2
      · exact hh.2 v hv
    · intro hh
      exact ⟨⟨hh.1,hh.2 u (by simp)⟩,fun v hv => hh.2 v (List.mem_cons_of_mem _ hv)⟩

theorem trim_trace_disjoint {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    {Q R : Finset G} {us : List (TrimmedPiece P T n ε C U)}
    (h : TrimTrace P T n ε C U Q us R) :
    us.Pairwise (fun u v => Disjoint u.vertices v.vertices) := by
  induction h with
  | stop _ _ => simp
  | @step Q R us u hs hg htail ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro v hv
    exact (block_disjoint_remainder Q u.vertices).mono_right (trim_trace_members htail v hv)

theorem trim_trace_charge {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    {Q R : Finset G} {us : List (TrimmedPiece P T n ε C U)}
    (h : TrimTrace P T n ε C U Q us R) : Q.card≤R.card+2*trimMass us := by
  induction h with
  | stop _ _ => simp [trimMass]
  | @step Q R us u hs hg htail ih =>
    have hc := remainder_charge Q u.vertices
    simp [trimMass] at *
    omega

theorem trim_trace_exists {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (choose : ∀ Q⊆P, 3*P.card≤5*Q.card →
      ∃ u : TrimmedPiece P T n ε C U, u.parent.source=Q) :
    ∀ Q⊆P, ∃ us R, TrimTrace P T n ε C U Q us R := by
  intro Q
  induction Q using Finset.strongInductionOn
  rename_i Q ih
  intro hQ
  by_cases hg : 3*P.card≤5*Q.card
  · obtain ⟨u,hu⟩ := choose Q hQ hg
    have hsub : u.vertices⊆Q := hu ▸ u.vertices_source
    obtain ⟨us,R,H⟩ := ih (remainder Q u.vertices)
      (remainder_strict Q u.vertices hsub u.nonempty)
      ((remainder_subset Q u.vertices).trans hQ)
    exact ⟨u::us,R,TrimTrace.step u hu hg H⟩
  · exact ⟨[],Q,TrimTrace.stop Q (by omega)⟩

theorem robust_trim_trace (P : Finset G) {n ε C U D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D)
    (h4 : ∀ Q⊆P, 3*P.card≤5*Q.card →
      D^4/(4096*n^(5+5*ε))≤(E4 Q:ℝ))
    (h4up : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
    (hTrimN : trimThreshold ε C T≤n) :
    ∃ us R, TrimTrace P T n ε C U P us R ∧
      us.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      P.card<5*trimMass us := by
  have hn : 1≤n := (le_max_left _ _).trans hN
  have hmargin := trim_dimension_margin he hsmall hTrimN
  have hlarge := uniform_target_two P (by linarith : 0<n) he hp hP hmargin
  have hA := binConstant_pos he
  have hK : 0≤8*coefficient ε C U*factor P n ε T := by
    unfold coefficient factor
    positivity
  have choose : ∀ Q⊆P, 3*P.card≤5*Q.card →
      ∃ u : TrimmedPiece P T n ε C U, u.parent.source=Q := by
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
    let v := liftPiece hQ u
    have hv : Quantitative n ε C U v := lift_quantitative hQ (by linarith) he hC hU u hgood
    obtain ⟨w,hw⟩ := trim_piece he hK v hv (hlarge v.height v.height_mem)
    refine ⟨w,?_⟩
    rw [hw]
    exact hu
  obtain ⟨us,R,H⟩ := trim_trace_exists choose P (Subset.rfl)
  have hs := trim_trace_stop H
  have hc := trim_trace_charge H
  exact ⟨us,R,H,trim_trace_disjoint H,by omega⟩

def trimHeightGroup {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U)) (j : ℕ) :=
  us.filter (fun u => u.parent.height=j)

theorem trim_height_total {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U)) :
    ∑ j ∈ range (bucketCount P), trimMass (trimHeightGroup us j)=trimMass us := by
  induction us with
  | nil => simp [trimHeightGroup,trimMass]
  | cons u us ih =>
    have he (j : ℕ) : trimMass (trimHeightGroup (u::us) j) =
        (if j=u.parent.height then u.vertices.card else 0)+trimMass (trimHeightGroup us j) := by
      by_cases h : j=u.parent.height
      · simp [trimHeightGroup,trimMass,h]
      · have h' : u.parent.height≠j := Ne.symm h
        simp [trimHeightGroup,trimMass,h,h']
    simp_rw [he]
    rw [sum_add_distrib,ih]
    have hh : ∑ j ∈ range (bucketCount P), (if j=u.parent.height then u.vertices.card else 0) =
        u.vertices.card := by simp [u.parent.height_mem]
    rw [hh]
    rfl

theorem trim_group_mass {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U)) (j : ℕ)
    (h : ∀ u∈us, u.parent.height=j) :
    trimMass us=us.length*targetSize n ε C T j := by
  induction us with
  | nil => simp [trimMass]
  | cons u us ih =>
    have hu := h u (by simp)
    have htail : ∀ v∈us, v.parent.height=j := fun v hv => h v (by simp [hv])
    have he := u.size_eq
    rw [hu] at he
    change u.vertices.card + trimMass us = (us.length+1)*targetSize n ε C T j
    rw [he,ih htail,Nat.add_mul]
    omega

theorem trimmed_common_height {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    {us : List (TrimmedPiece P T n ε C U)} {R : Finset G}
    (H : TrimTrace P T n ε C U P us R) :
    ∃ j∈range (bucketCount P),
      let vs := trimHeightGroup us j
      vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      P.card<5*bucketCount P*(vs.length*targetSize n ε C T j) ∧
      ∀ u∈vs, u.parent.height=j ∧ u.vertices.card=targetSize n ε C T j := by
  have hs := trim_trace_stop H
  have hc := trim_trace_charge H
  have hcover : P.card<5*trimMass us := by omega
  obtain ⟨j,hj,hm⟩ := exists_max_image (range (bucketCount P))
    (fun j => trimMass (trimHeightGroup us j))
    ⟨0,mem_range.mpr (by unfold bucketCount; omega)⟩
  have hmass : trimMass us≤bucketCount P*trimMass (trimHeightGroup us j) := by
    rw [←trim_height_total]
    calc
      _ ≤ ∑ _k ∈ range (bucketCount P), trimMass (trimHeightGroup us j) := sum_le_sum hm
      _ = _ := by simp
  have hh : ∀ u∈trimHeightGroup us j, u.parent.height=j := by
    intro u hu
    have h := (List.mem_filter.mp hu).2
    simpa using h
  refine ⟨j,hj,(trim_trace_disjoint H).sublist List.filter_sublist,?_,?_⟩
  · have hle := Nat.mul_le_mul_left 5 hmass
    rw [←mul_assoc,trim_group_mass _ j hh] at hle
    exact hcover.trans_le hle
  · intro u hu
    exact ⟨hh u hu,by rw [←hh u hu]; exact u.size_eq⟩

#print axioms target_le_block
#print axioms target_two
#print axioms target_rounded
#print axioms trim_dimension_margin
#print axioms uniform_target_two
#print axioms TrimmedPiece.mass_floor
#print axioms trim_piece
#print axioms trim_trace_recovery
#print axioms trim_trace_charge
#print axioms trim_trace_exists
#print axioms trim_trace_disjoint
#print axioms robust_trim_trace
#print axioms trim_height_total
#print axioms trim_group_mass
#print axioms trimmed_common_height
end SpectrumTrimmedOrbit
