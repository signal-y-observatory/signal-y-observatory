import SpectrumTrimmedFamily

/-! The common displacement family is not merely dense in aggregate.
Recover actual individual trimmed blocks retaining a uniform fraction
of selected edges. A separate diagonal budget permits nonzero
displacements without changing the original witnesses. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDenseBlock SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
namespace SpectrumDenseSelectedBlocks
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def localEdges {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (F : Finset (G × G)) (u : TrimmedPiece P T n ε C U) :=
  u.edges ∩ F

def localUnion {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (F : Finset (G × G)) : List (TrimmedPiece P T n ε C U) → Finset (G × G)
  | [] => ∅
  | u::us => localEdges F u ∪ localUnion F us

def localMass {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (F : Finset (G × G)) (us : List (TrimmedPiece P T n ε C U)) : ℕ :=
  (us.map fun u => (localEdges F u).card).sum

theorem local_union_exact {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (F : Finset (G × G)) (us : List (TrimmedPiece P T n ε C U)) :
    localUnion F us=trimEdgeUnion us∩F := by
  induction us with
  | nil => simp [localUnion,trimEdgeUnion]
  | cons u us ih =>
    rw [localUnion,trimEdgeUnion,ih]
    ext p
    simp only [localEdges,mem_inter,mem_union]
    tauto

theorem local_union_card {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (F : Finset (G × G)) (us : List (TrimmedPiece P T n ε C U))
    (h : us.Pairwise fun u v => Disjoint u.vertices v.vertices) :
    (localUnion F us).card=localMass F us := by
  induction us with
  | nil => simp [localUnion,localMass]
  | cons u us ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    have hd : Disjoint (localEdges F u) (localUnion F us) := by
      rw [local_union_exact,disjoint_left]
      intro p hp hrest
      obtain ⟨v,hv,hpv⟩ := (union_mem us p).mp (mem_inter.mp hrest).1
      exact (disjoint_left.mp (hhead v hv))
        (mem_product.mp (u.edge_endpoints (mem_inter.mp hp).1)).1
        (mem_product.mp (v.edge_endpoints hpv)).1
    rw [localUnion,card_union_of_disjoint hd,ih htail]
    try rfl

theorem local_mass_exact {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (F : Finset (G × G)) (us : List (TrimmedPiece P T n ε C U))
    (h : us.Pairwise fun u v => Disjoint u.vertices v.vertices)
    (hF : F⊆trimEdgeUnion us) :
    localMass F us=F.card := by
  rw [←local_union_card F us h,local_union_exact]
  exact congrArg card (inter_eq_right.mpr hF)

theorem local_bound {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (F : Finset (G × G)) (u : TrimmedPiece P T n ε C U) :
    (localEdges F u).card≤u.vertices.card^2 := by
  have hsub : localEdges F u⊆u.vertices ×ˢ u.vertices :=
    fun p hp => u.edge_endpoints (mem_inter.mp hp).1
  simpa [pow_two] using card_le_card hsub

section Weighted
variable {A : Type*}

def mass (w : A → ℕ) (xs : List A) : ℕ := (xs.map w).sum

def heavy (w : A → ℕ) (k q : ℕ) (xs : List A) : List A :=
  xs.filter fun a => q≤2*k*w a

/-- A discarded item costs at most one q in the scaled sum. -/
theorem heavy_charge (w : A → ℕ) (k q : ℕ) (xs : List A) :
    2*k*mass w xs≤2*k*mass w (heavy w k q xs)+xs.length*q := by
  induction xs with
  | nil => simp [mass,heavy]
  | cons u us ih =>
    by_cases h : q≤2*k*w u
    · simp only [mass,heavy,List.filter_cons,decide_eq_true_eq.mpr h,if_true,
        List.map_cons,List.sum_cons,List.length_cons] at *
      rw [Nat.mul_add,Nat.mul_add,Nat.add_mul]
      omega
    · simp only [mass,heavy,List.filter_cons,decide_eq_false_iff_not.mpr h,Bool.false_eq_true,if_false,
        List.map_cons,List.sum_cons,List.length_cons] at *
      rw [Nat.mul_add,Nat.add_mul]
      omega

/-- At least half the weight survives at a uniform scaled degree. -/
theorem heavy_half (w : A → ℕ) (xs : List A) (hk : 0<xs.length) :
    mass w xs≤2*mass w (heavy w xs.length (mass w xs) xs) := by
  have h := heavy_charge w xs.length (mass w xs) xs
  have h' : xs.length*mass w xs≤xs.length*
      (2*mass w (heavy w xs.length (mass w xs) xs)) := by
    nlinarith only [h]
  exact Nat.le_of_mul_le_mul_left h' hk

theorem mass_bound (w : A → ℕ) (xs : List A) (b : ℕ)
    (h : ∀ a∈xs, w a≤b) : mass w xs≤xs.length*b := by
  induction xs with
  | nil => simp [mass]
  | cons u us ih =>
    change w u+mass w us≤(us.length+1)*b
    rw [Nat.add_mul,one_mul]
    exact (Nat.add_le_add (h u List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))).trans_eq (Nat.add_comm _ _)

end Weighted

def denseBlocks {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (F : Finset (G × G)) (us : List (TrimmedPiece P T n ε C U)) :=
  heavy (fun u => (localEdges F u).card) us.length F.card us

/-- The retained individual blocks have the original common size,
pairwise disjoint vertices and a uniform local selected-edge floor.
The edge count is over the actual preserved subgraphs. -/
theorem dense_selection {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (F : Finset (G × G)) (us : List (TrimmedPiece P T n ε C U)) (s : ℕ)
    (hpair : us.Pairwise fun u v => Disjoint u.vertices v.vertices)
    (hF : F⊆trimEdgeUnion us) (hpos : 0<F.card)
    (hsize : ∀ u∈us, u.vertices.card=s) :
    let vs := denseBlocks F us
    vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
    F.card≤2*(localUnion F vs).card ∧
    F.card≤2*vs.length*s^2 ∧
    localUnion F vs⊆F ∧
    ∀ u∈vs, u∈us ∧ u.vertices.card=s ∧
      F.card≤2*us.length*(localEdges F u).card ∧
      (localEdges F u).Nonempty := by
  let w := fun u : TrimmedPiece P T n ε C U => (localEdges F u).card
  let vs := denseBlocks F us
  have hmass : mass w us=F.card := local_mass_exact F us hpair hF
  have hk : 0<us.length := by
    by_contra! hz
    have hz' : us=[] := List.length_eq_zero_iff.mp (by omega)
    rw [hz'] at hmass
    simp [mass] at hmass
    omega
  have hhalf := heavy_half w us hk
  rw [hmass] at hhalf
  change F.card≤2*localMass F vs at hhalf
  have hp : vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) :=
    hpair.sublist List.filter_sublist
  have hb : ∀ u∈vs, w u≤s^2 := by
    intro u hu
    have hu' := (List.mem_filter.mp hu).1
    have h := local_bound F u
    rwa [hsize u hu'] at h
  have hbound := mass_bound w vs (s^2) hb
  have hcount : F.card≤2*vs.length*s^2 := by
    calc
      _ ≤ 2*localMass F vs := hhalf
      _ ≤ 2*(vs.length*s^2) := Nat.mul_le_mul_left 2 hbound
      _ = _ := by ring
  refine ⟨hp,by rwa [local_union_card F vs hp],hcount,?_,?_⟩
  · rw [local_union_exact]
    exact inter_subset_right
  · intro u hu
    have hu' := List.mem_filter.mp hu
    have hfloor : F.card≤2*us.length*(localEdges F u).card := by simpa using hu'.2
    refine ⟨hu'.1,hsize u hu'.1,hfloor,card_pos.mp ?_⟩
    by_contra! hz
    have hz' : (localEdges F u).card=0 := by omega
    rw [hz',mul_zero] at hfloor
    omega

def offEdges (F : Finset (G × G)) := F.filter fun p => p.1≠p.2

def diagonalEdges (F : Finset (G × G)) := F.filter fun p => p.1=p.2

omit [AddCommGroup G] [Fintype G] in
theorem diagonal_budget (P : Finset G) (F : Finset (G × G)) (hF : F⊆P ×ˢ P) :
    (diagonalEdges F).card≤P.card := by
  have hs : diagonalEdges F⊆P.image (fun a => (a,a)) := by
    intro p hp
    obtain ⟨hp,hdiag⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp (hF hp)
    exact mem_image.mpr ⟨p.1,h1,Prod.ext rfl hdiag⟩
  exact (card_le_card hs).trans card_image_le

omit [AddCommGroup G] [Fintype G] in
theorem nonzero_mass (P : Finset G) (F : Finset (G × G))
    (hF : F⊆P ×ˢ P) (hbig : 2*P.card≤F.card) :
    F.card≤2*(offEdges F).card := by
  have hsplit : (diagonalEdges F).card+(offEdges F).card=F.card :=
    card_filter_add_card_filter_not (s:=F) (fun p => p.1=p.2)
  have hd := diagonal_budget P F hF
  omega

theorem source_diagonal_margin {p F s J : ℕ} {a c f : ℝ}
    (hc : 0≤c) (hf : 0≤f)
    (hfloor : a^4*(p:ℝ)*(s:ℝ)<80*c*f*(J:ℝ)^2*(F:ℝ))
    (hmargin : 160*c*f*(J:ℝ)^2≤a^4*(s:ℝ)) :
    2*p<F := by
  have hmul := mul_le_mul_of_nonneg_right hmargin (by positivity : 0≤(p:ℝ))
  by_contra! h
  have hr : (F:ℝ)≤2*(p:ℝ) := by exact_mod_cast h
  have hupper := mul_le_mul_of_nonneg_left hr
    (by positivity : 0≤80*c*f*(J:ℝ)^2)
  nlinarith only [hmul,hupper,hfloor]

def lowerExponent (T : ℕ) (ε : ℝ) : ℝ := 1-(charge T+9:ℝ)*ε
def upperExponent (T : ℕ) (ε : ℝ) : ℝ :=
  2*((3+3*ε)/(T:ℝ))+(56+4*(charge T:ℝ))*ε

def diagonalThreshold (T : ℕ) (ε C U : ℝ) : ℝ :=
  max 1 ((160*16384*256*coefficient ε C U*(binConstant ε)^5 /
    (retainedConstant ε C T)^5)^4)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- Upper scale of the common family: its bin count and moment factor
are controlled by the original source cardinality. -/
theorem factor_bins_bound (P : Finset G) {T : ℕ} {n ε : ℝ}
    (hT : 0<T) (hn : 1≤n) (he : 0<ε) (hp : 0<P.card)
    (hP : (P.card:ℝ)≤16*n^(3+3*ε)) :
    factor P n ε T*(bucketCount P:ℝ)^2≤
      256*(binConstant ε)^2*n^(upperExponent T ε) := by
  have hn0 : 0<n := by linarith
  have hA := binConstant_pos he
  have hJ := bin_bound P hn he hp hP
  have ht : (1:ℝ)≤T := by exact_mod_cast hT
  have ht0 : 0<(T:ℝ) := by linarith
  have hpow := Real.rpow_le_rpow (by positivity : 0≤(P.card:ℝ)) hP
    (by positivity : 0≤1/(T:ℝ))
  rw [Real.mul_rpow (by norm_num : 0≤(16:ℝ)) (by positivity : 0≤n^(3+3*ε)),
    ←Real.rpow_mul hn0.le] at hpow
  have h16 : (16:ℝ)^(1/(T:ℝ))≤16 := by
    calc
      _ ≤ (16:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_iff₀ ht0).mpr (by simpa using ht))
      _ = _ := Real.rpow_one _
  have hroot : (P.card:ℝ)^(1/(T:ℝ))≤16*n^((3+3*ε)/(T:ℝ)) := by
    apply hpow.trans
    rw [mul_one_div]
    exact mul_le_mul_of_nonneg_right h16 (by positivity)
  let x := (3+3*ε)/(T:ℝ)
  let y := (54+4*(charge T:ℝ))*ε
  have hx : (n^x)^2=n^(2*x) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
    congr 1
    push_cast
    ring
  have he2 : (n^ε)^2=n^(2*ε) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
    congr 1
    push_cast
    ring
  unfold factor
  calc
    _ ≤ (16*n^x)^2*n^y*(binConstant ε*n^ε)^2 := by gcongr
    _ = 256*(binConstant ε)^2*(n^(2*x)*n^y*n^(2*ε)) := by
      rw [mul_pow,mul_pow,hx,he2]
      ring
    _ = _ := by
      rw [←Real.rpow_add hn0,←Real.rpow_add hn0]
      unfold upperExponent x y
      congr 2
      ring

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- The earlier block-size floor and the dimension threshold imply
that diagonal edges consume less than half the selected mass.
The explicit exponent margin is positive for a sufficiently long
fixed horizon and sufficiently small epsilon. -/
theorem diagonal_eventually (P : Finset G) {T j s : ℕ} {n ε C U : ℝ}
    (hT : 0<T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hj : j∈range (bucketCount P))
    (hsize : retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)≤
      1024*(binConstant ε)^3*(2:ℝ)^j*(s:ℝ))
    (hExp : upperExponent T ε+1/4≤lowerExponent T ε)
    (hN : diagonalThreshold T ε C U≤n) :
    160*coefficient ε C U*factor P n ε T*(bucketCount P:ℝ)^2≤
      (retainedConstant ε C T)^4*(s:ℝ) := by
  have hn0 : 0<n := by linarith
  have hA := binConstant_pos he
  have ha := retained_pos (ε:=ε) (C:=C) (T:=T) he
  have hc : 0≤coefficient ε C U := by unfold coefficient; positivity
  have hbins := factor_bins_bound P hT hn he hp hP
  have hj' : j≤Nat.log 2 P.card := by
    have h := mem_range.mp hj
    unfold bucketCount at h
    omega
  have hnat : (2:ℕ)^j≤P.card :=
    (Nat.pow_le_pow_right (by decide) hj').trans (Nat.pow_log_le_self 2 (Nat.ne_of_gt hp))
  have hr : (2:ℝ)^j≤16*n^(3+3*ε) :=
    (show (2:ℝ)^j≤P.card by exact_mod_cast hnat).trans hP
  have hsplit : n^(4-(charge T+6:ℝ)*ε)=n^(lowerExponent T ε)*n^(3+3*ε) := by
    rw [←Real.rpow_add hn0]
    unfold lowerExponent
    congr 1
    ring
  have hlow : retainedConstant ε C T*n^(lowerExponent T ε)≤
      16384*(binConstant ε)^3*(s:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<n^(3+3*ε))
    calc
      _ = retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε) := by rw [hsplit]; ring
      _ ≤ _ := hsize
      _ ≤ 1024*(binConstant ε)^3*(16*n^(3+3*ε))*(s:ℝ) := by gcongr
      _ = _ := by ring
  let K := 160*16384*256*coefficient ε C U*(binConstant ε)^5 /
    (retainedConstant ε C T)^5
  have hK : 0≤K := by dsimp [K]; positivity
  have hK4 : K^4≤n := (le_max_right _ _).trans hN
  have hroot := Real.rpow_le_rpow (pow_nonneg hK 4) hK4
    (by norm_num : 0≤(1/4:ℝ))
  rw [←Real.rpow_natCast,←Real.rpow_mul hK] at hroot
  norm_num at hroot
  have hscale : K*n^(upperExponent T ε)≤n^(lowerExponent T ε) := by
    calc
      _ ≤ n^(1/4:ℝ)*n^(upperExponent T ε) :=
        mul_le_mul_of_nonneg_right hroot (by positivity)
      _ = n^(upperExponent T ε+1/4) := by
        rw [←Real.rpow_add hn0,add_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn hExp
  have hleft : 160*16384*256*coefficient ε C U*(binConstant ε)^5*
      n^(upperExponent T ε)≤(retainedConstant ε C T)^5*n^(lowerExponent T ε) := by
    have hcancel : (retainedConstant ε C T)^5*K =
        160*16384*256*coefficient ε C U*(binConstant ε)^5 := by
      dsimp [K]
      field_simp [ne_of_gt ha]
    calc
      _ = (retainedConstant ε C T)^5*(K*n^(upperExponent T ε)) := by
        rw [←mul_assoc,hcancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hright := mul_le_mul_of_nonneg_left hlow (by positivity :
    0≤(retainedConstant ε C T)^4)
  have hpositive : 0<16384*(binConstant ε)^3 := by positivity
  apply le_of_mul_le_mul_left _ hpositive
  calc
    _ = (16384*(binConstant ε)^3)*
        (160*coefficient ε C U*(factor P n ε T*(bucketCount P:ℝ)^2)) := by ring
    _ ≤ (16384*(binConstant ε)^3)*
        (160*coefficient ε C U*(256*(binConstant ε)^2*n^(upperExponent T ε))) := by gcongr
    _ ≤ _ := by
      calc
        _ = 160*16384*256*coefficient ε C U*(binConstant ε)^5*
          n^(upperExponent T ε) := by ring
        _ ≤ (retainedConstant ε C T)^5*n^(lowerExponent T ε) := hleft
        _ = (retainedConstant ε C T)^4*
          (retainedConstant ε C T*n^(lowerExponent T ε)) := by ring
        _ ≤ (retainedConstant ε C T)^4*(16384*(binConstant ε)^3*(s:ℝ)) := hright
        _ = _ := by ring

/-- If the explicit source diagonal margin holds, select individual
blocks from nonzero differences only. Every surviving edge belongs
to the original selected family, and its ordered endpoints remain
in the original trimmed block. -/
theorem nonzero_dense_selection {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U)) (l s : ℕ)
    (hpair : us.Pairwise fun u v => Disjoint u.vertices v.vertices)
    (hsize : ∀ u∈us, u.vertices.card=s)
    (letF : 0<(selectedEdges (trimEdgeUnion us) l).card)
    (hbig : 2*P.card≤(selectedEdges (trimEdgeUnion us) l).card) :
    let W := trimEdgeUnion us
    let F := selectedEdges W l
    let D := offEdges F
    let vs := denseBlocks D us
    vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
    F.card≤4*(localUnion D vs).card ∧
    F.card≤4*vs.length*s^2 ∧
    ∀ u∈vs, u∈us ∧ u.vertices.card=s ∧
      D.card≤2*us.length*(localEdges D u).card ∧ (localEdges D u).Nonempty ∧
      ∀ p∈localEdges D u, p∈u.edges ∧ p∈F ∧ p∈P ×ˢ P ∧
        p.1-p.2∈edgeBand W l ∧ p.1-p.2≠0 := by
  let W := trimEdgeUnion us
  let F := selectedEdges W l
  let D := offEdges F
  have hFW : F⊆W := filter_subset _ _
  have hFP : F⊆P ×ˢ P := hFW.trans (union_original us)
  have hD : D⊆F := filter_subset _ _
  have hmass := nonzero_mass P F hFP hbig
  change F.card≤2*D.card at hmass
  change 0<F.card at letF
  have hdpos : 0<D.card := by omega
  obtain ⟨hp,hhalf,hcount,hsub,hlocal⟩ :=
    dense_selection D us s hpair (hD.trans hFW) hdpos hsize
  refine ⟨hp,?_,?_,?_⟩
  · change F.card≤4*(localUnion D (denseBlocks D us)).card
    calc
      _ ≤ 2*D.card := hmass
      _ ≤ 2*(2*(localUnion D (denseBlocks D us)).card) := Nat.mul_le_mul_left 2 hhalf
      _ = _ := by ring
  · change F.card≤4*(denseBlocks D us).length*s^2
    calc
      _ ≤ 2*D.card := hmass
      _ ≤ 2*(2*(denseBlocks D us).length*s^2) := Nat.mul_le_mul_left 2 hcount
      _ = _ := by ring
  · intro u hu
    obtain ⟨hu',hcard,hfloor,hnon⟩ := hlocal u hu
    refine ⟨hu',hcard,hfloor,hnon,?_⟩
    intro p hp
    obtain ⟨he,hpD⟩ := mem_inter.mp hp
    obtain ⟨hpF,hne⟩ := mem_filter.mp hpD
    have hband := (mem_filter.mp hpF).2
    exact ⟨he,hpF,hFP hpF,hband,sub_ne_zero.mpr hne⟩

/-- A specific finite-horizon and small-exponent gate supplies the
positive diagonal-loss margin; it is not a new source assumption. -/
theorem diagonal_exponent_gate {T : ℕ} {ε : ℝ}
    (hT : 24≤T) (he : 0<ε)
    (hsmall : ε*(5*(charge T:ℝ)+66)≤1/2) :
    upperExponent T ε+1/4≤lowerExponent T ε := by
  have ht : (24:ℝ)≤T := by exact_mod_cast hT
  have ht0 : 0<(T:ℝ) := by linarith
  have ht' := mul_le_mul_of_nonneg_right ht (by positivity : 0≤(1+ε)/4)
  have hdiv : 2*((3+3*ε)/(T:ℝ))≤(1+ε)/4 := by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ ht0).mpr (by nlinarith only [ht'])
  unfold upperExponent lowerExponent
  nlinarith only [hdiv,hsmall,he.le]

/-- Compose the common-height family with the explicit diagonal gate
and the individual-block selection. The same F and its nonzero
subfamily are carried into the selected block graph. -/
theorem source_dense_family {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (hT : 24≤T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hsmall : ε*(5*(charge T:ℝ)+66)≤1/2)
    (hN : diagonalThreshold T ε C U≤n)
    {us : List (TrimmedPiece P T n ε C U)} {R : Finset G}
    (H : TrimTrace P T n ε C U P us R) :
    ∃ j∈range (bucketCount P), ∃ l∈range (bucketCount P),
      let ws := trimHeightGroup us j
      let W := trimEdgeUnion ws
      let F := selectedEdges W l
      let D := offEdges F
      let vs := denseBlocks D ws
      let s := targetSize n ε C T j
      vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      2≤s ∧
      (retainedConstant ε C T)^4*(P.card:ℝ)*(s:ℝ)<
        80*coefficient ε C U*factor P n ε T*(bucketCount P:ℝ)^2*(F.card:ℝ) ∧
      2*P.card<F.card ∧
      F.card≤4*(localUnion D vs).card ∧
      F.card≤4*vs.length*s^2 ∧
      ∀ u∈vs, u∈ws ∧ u.vertices.card=s ∧
        D.card≤2*ws.length*(localEdges D u).card ∧ (localEdges D u).Nonempty ∧
        ∀ p∈localEdges D u, p∈u.edges ∧ p∈F ∧ p∈P ×ˢ P ∧
          p.1-p.2∈edgeBand W l ∧ p.1-p.2≠0 := by
  obtain ⟨j,hj,l,hl,hpair,hcover,hs,hcard,hW,hF,hMass,hLower,hUpper,hS,hfloor,
    hsize,hscaled,hbudget,hbudget',hpop⟩ :=
      common_height_family he (by linarith : 0<n) hC hU H
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let F := selectedEdges W l
  let s := targetSize n ε C T j
  have hmargin := diagonal_eventually P (by omega : 0<T) hn he hC hU hp hP hj
    hsize (diagonal_exponent_gate hT he hsmall) hN
  have hA := binConstant_pos he
  have hc : 0≤coefficient ε C U := by unfold coefficient; positivity
  have hf : 0≤factor P n ε T := by unfold factor; positivity
  have hbig := source_diagonal_margin hc hf hfloor hmargin
  have hsize' : ∀ u∈ws, u.vertices.card=s := by
    intro u hu
    have hh := List.mem_filter.mp hu
    have hh' : u.parent.height=j := by simpa using hh.2
    simpa only [hh'] using u.size_eq
  have hpos' : 0<(selectedEdges (trimEdgeUnion ws) l).card :=
    (Nat.zero_le _).trans_lt hbig
  obtain ⟨hpair',hhalf,hcount,hlocal⟩ :=
    nonzero_dense_selection ws l s hpair hsize' hpos' hbig.le
  exact ⟨j,hj,l,hl,hpair',hs,hfloor,hbig,hhalf,hcount,hlocal⟩

#print axioms local_union_exact
#print axioms local_mass_exact
#print axioms heavy_charge
#print axioms heavy_half
#print axioms dense_selection
#print axioms diagonal_budget
#print axioms nonzero_mass
#print axioms source_diagonal_margin
#print axioms factor_bins_bound
#print axioms diagonal_eventually
#print axioms diagonal_exponent_gate
#print axioms source_dense_family
#print axioms nonzero_dense_selection
end SpectrumDenseSelectedBlocks
