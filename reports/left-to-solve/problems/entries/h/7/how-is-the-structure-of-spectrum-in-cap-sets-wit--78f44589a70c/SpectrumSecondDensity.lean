import SpectrumUniverseScale

/-! Convert the verified whole-block energy into lower size and
incidence bounds for the actual second-level vertices. No common-pool
element is inserted into a local graph without its original witness. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module MixedEnergyGraph SpectrumWideSecondLevel SpectrumUniverseScale
open SpectrumRankBudget SpectrumRankLocalCover SpectrumFirstLevelPool
namespace SpectrumSecondDensity
set_option maxHeartbeats 1500000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def densityConstant (M : ℝ) (m : ℕ) : ℝ :=
  64*(16385*M^23)^2*(2048*M^4)^3*(524288*M^29)^2*
    (1088*(poolConstant (2*M) m)^4)

def universeConstant (M C : ℝ) (m : ℕ) : ℝ :=
  C*(firstConstant M)^4*(secondConstant M m)^2

def densityBase (M C : ℝ) (m : ℕ) : ℝ :=
  max 1 (universeConstant M C m*densityConstant M m)

def densityBudget (M C X : ℝ) (m : ℕ) : ℕ :=
  ⌈densityBase M C m*X^982⌉₊

/-- Cancel the positive block size and dimension only after retaining
the same selected energy and the original incidence counts. -/
theorem incidence_scale {s v R E k q i : ℕ} {n W F X D0 : ℝ}
    (hn : 0<n) (hs : 0<s) (hW : 0≤W) (hF : 0≤F)
    (hHeight : n≤F*(v:ℝ))
    (hE : (s:ℝ)*(v:ℝ)^2≤16*(R:ℝ)^2*W^3*(E:ℝ))
    (hinc : E≤4*k*i) (hi : i≤s*q)
    (hFactor : 64*(R:ℝ)^2*W^3*F^2*(k:ℝ)≤D0*n*X^146)
    (hD : 0≤D0) (hX : 0≤X) :
    (s:ℝ)*n≤D0*X^146*(i:ℝ) ∧ n≤D0*X^146*(q:ℝ) := by
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have hinc' : (E:ℝ)≤4*(k:ℝ)*(i:ℝ) := by exact_mod_cast hinc
  have hi' : (i:ℝ)≤(s:ℝ)*q := by exact_mod_cast hi
  have h : (s:ℝ)*n^2≤D0*n*X^146*(i:ℝ) := calc
    _ ≤ (s:ℝ)*(F*(v:ℝ))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hHeight _) hs'.le
    _ = F^2*((s:ℝ)*(v:ℝ)^2) := by ring
    _ ≤ F^2*(16*(R:ℝ)^2*W^3*(E:ℝ)) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ F^2*(16*(R:ℝ)^2*W^3*(4*(k:ℝ)*(i:ℝ))) := by gcongr
    _ = (64*(R:ℝ)^2*W^3*F^2*k)*(i:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hFactor (by positivity)
  have h1 : (s:ℝ)*n≤D0*X^146*(i:ℝ) := by
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = (s:ℝ)*n^2 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have h2 : n≤D0*X^146*(q:ℝ) := by
    apply le_of_mul_le_mul_left _ hs'
    calc
      _ ≤ D0*X^146*(i:ℝ) := h1
      _ ≤ D0*X^146*((s:ℝ)*q) := by gcongr
      _ = _ := by ring
  exact ⟨h1,h2⟩

theorem density_envelope {R W F Kcap n X M : ℝ} {m : ℕ}
    (hM : 1≤M) (hn : 0≤n) (hX : 1≤X)
    (hR : 0≤R) (hW : 0≤W) (hF : 0≤F) (hK : 0≤Kcap)
    (hRb : R≤16385*M^23*X^23)
    (hWb : W≤2048*M^4*X^4)
    (hFb : F≤524288*M^29*X^32)
    (hKb : Kcap≤1088*(poolConstant (2*M) m)^4*n*X^24) :
    64*R^2*W^3*F^2*Kcap≤densityConstant M m*n*X^146 := by
  have hM0 : 0≤M := by linarith
  have hX0 : 0≤X := by linarith
  calc
    _ ≤64*(16385*M^23*X^23)^2*(2048*M^4*X^4)^3*
        (524288*M^29*X^32)^2*(1088*(poolConstant (2*M) m)^4*n*X^24) := by gcongr
    _ = _ := by unfold densityConstant; ring

/-- The actual mixed energy supplies the density needed for the
restricted-graph extractor; the whole universe is only an upper bound. -/
theorem local_density {s v R p E k q i : ℕ} {n ε θ δ M Z : ℝ} {bins m : ℕ} {C : ℝ}
    (hn : 1≤n) (hθ : 0≤θ) (he : 0≤ε) (heθ : ε≤θ) (hM : 1≤M)
    (hδ : 0≤δ) (hδθ : δ≤θ) (hZe : Z=M*n^δ)
    (hC : 0≤C) (hs : 0<s)
    (hRb : (R:ℝ)≤16384*Z^23+1) (hbins : (bins:ℝ)≤Z)
    (hvfloor : n≤524288*Z^29*n^(3*ε)*(v:ℝ))
    (hrow : (s:ℝ)≤2048*Z^2*(bins:ℝ)^2*(p:ℝ))
    (hE : p^3*v^2≤16*R^2*s^2*E) (hinc : E≤4*k*i) (hi : i≤s*q)
    (hK : (k:ℝ)≤1088*(poolConstant (2*M) m)^4*n^(1+24*θ))
    (hUniverse : (q:ℝ)≤universeConstant M C m*n*(n^θ)^836) :
    n≤densityConstant M m*(n^θ)^146*(q:ℝ) ∧
    s*q≤densityBudget M C (n^θ) m*i := by
  let X := n^θ
  let W := 2048*Z^2*(bins:ℝ)^2
  let F := 524288*Z^29*n^(3*ε)
  let K := 1088*(poolConstant (2*M) m)^4*n^(1+24*θ)
  let U := universeConstant M C m
  let D0 := densityConstant M m
  have hn' : 0<n := by linarith
  have hX : 1≤X := Real.one_le_rpow hn hθ
  have hX0 : 0≤X := by linarith
  have hM0 : 0≤M := by linarith
  obtain ⟨hZ,hZX⟩ := z_envelope hn hM hδ hδθ
  rw [←hZe] at hZ hZX
  have hZ0 : 0≤Z := by linarith
  have hW : 0≤W := by unfold W; positivity
  have hF : 0≤F := by unfold F; positivity
  have hD : 0≤D0 := by unfold D0 densityConstant; positivity
  have hU : 0≤U := by unfold U universeConstant; positivity
  have hRb' : (R:ℝ)≤16385*M^23*X^23 := ratio_envelope hZ hZX hRb
  have hWb : W≤2048*M^4*X^4 := calc
    _ ≤2048*(M*X)^2*(M*X)^2 := by unfold W; gcongr; exact hbins.trans hZX
    _ = _ := by ring
  have hpow (a : ℕ) : X^a=n^(θ*(a:ℝ)) := by
    unfold X
    rw [←Real.rpow_natCast,←Real.rpow_mul hn'.le]
  have hKb : K≤1088*(poolConstant (2*M) m)^4*n*X^24 := by
    unfold K
    rw [hpow]
    have h : n^(1+24*θ)=n*n^(θ*(24:ℝ)) := by
      rw [Real.rpow_add hn',Real.rpow_one]
      congr 2 <;> ring
    rw [h]; ring_nf; rfl
  have hFb : F≤524288*M^29*X^32 := calc
    _ ≤524288*(M*X)^29*X^3 := by
      unfold F
      gcongr
      rw [hpow]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)
    _ = _ := by ring
  have hFactor : 64*(R:ℝ)^2*W^3*F^2*(k:ℝ)≤D0*n*X^146 := calc
    _ ≤64*(R:ℝ)^2*W^3*F^2*K := by gcongr
    _ ≤ _ := density_envelope hM hn'.le hX (by positivity) hW hF (by unfold K; positivity)
      hRb' hWb hFb hKb
  have hE' := energy_floor hs hW hrow hE
  obtain ⟨hsInc,hq⟩ := incidence_scale hn' hs hW hF hvfloor hE' hinc hi hFactor hD hX0
  have hbase : U*D0≤densityBase M C m := le_max_right _ _
  have hraw : (s:ℝ)*q≤U*D0*X^982*(i:ℝ) := by
    apply le_of_mul_le_mul_left _ hn'
    calc
      _ = ((s:ℝ)*n)*(q:ℝ) := by ring
      _ ≤ (D0*X^146*(i:ℝ))*(U*n*X^836) :=
        mul_le_mul hsInc hUniverse (by positivity) (by positivity)
      _ = _ := by ring
  have hceil : densityBase M C m*X^982≤(densityBudget M C X m:ℝ) := Nat.le_ceil _
  have hh : (s:ℝ)*q≤(densityBudget M C X m:ℝ)*(i:ℝ) := calc
    _ ≤U*D0*X^982*(i:ℝ) := hraw
    _ ≤densityBase M C m*X^982*(i:ℝ) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hceil (by positivity)
  exact ⟨hq,by exact_mod_cast hh⟩

def auxiliaryConstant (M C : ℝ) (m : ℕ) : ℝ :=
  2*(densityBase M C m+1)

theorem density_budget_envelope {M C X : ℝ} {m : ℕ} (hX : 1≤X) :
    0<densityBudget M C X m ∧
      (densityBudget M C X m:ℝ)≤(densityBase M C m+1)*X^982 := by
  have hbase : 1≤densityBase M C m := le_max_left _ _
  have hx : 1≤X^982 := one_le_pow₀ hX
  have hnext := Nat.ceil_lt_add_one (show 0≤densityBase M C m*X^982 by positivity [show 0≤densityBase M C m by linarith,show 0≤X by linarith])
  have hpos : 0<densityBudget M C X m := by
    have h := Nat.le_ceil (densityBase M C m*X^982)
    have h' : 1≤densityBase M C m*X^982 := one_le_mul_of_one_le_of_one_le hbase hx
    by_contra! hz
    have hz' : densityBudget M C X m=0 := by omega
    change densityBase M C m*X^982≤(densityBudget M C X m:ℝ) at h
    rw [hz',Nat.cast_zero] at h
    linarith
  refine ⟨hpos,?_⟩
  change (densityBudget M C X m:ℝ)<densityBase M C m*X^982+1 at hnext
  nlinarith only [hnext,hx]

/-- The second popularity orbit has its own horizon. Its initial
threshold only depends on the closed density loss, not on a local
choice of graph vertices. -/
theorem auxiliary_ceiling {M C n θ : ℝ} {m : ℕ} (hn : 1≤n) (hθ : 0≤θ) :
    (2*densityBudget M C (n^θ) m)^2≤
      scaleCeiling (auxiliaryConstant M C m*n^(20*θ)) := by
  let X := n^θ
  let A := auxiliaryConstant M C m
  have hX : 1≤X := Real.one_le_rpow hn hθ
  have hA : 1≤A := by unfold A auxiliaryConstant; have h := le_max_left 1 (universeConstant M C m*densityConstant M m); change 1≤densityBase M C m at h; linarith
  have hL := (density_budget_envelope (M:=M) (C:=C) (m:=m) hX).2
  have hL' : 2*(densityBudget M C X m:ℝ)≤A*X^982 := by unfold A auxiliaryConstant; linarith only [hL]
  have hPow : X^20=n^(20*θ) := by
    unfold X
    rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith : 0≤n)]
    norm_num
    congr 1 <;> ring
  have hcast : (((2*densityBudget M C X m)^2:ℕ):ℝ) ≤ (scaleCeiling (A*n^(20*θ)):ℝ) := by
    push_cast
    calc
      _ ≤ (A*X^982)^2 := pow_le_pow_left₀ (by positivity) hL' _
      _ = A^2*X^1964 := by ring
      _ ≤ A^100*X^2000 := by gcongr <;> norm_num
      _ = (A*n^(20*θ))^100 := by rw [←hPow]; ring
      _ ≤ (1024*(16385:ℝ)^2)^2*(A*n^(20*θ))^100 := by
        have h : (1:ℝ)≤(1024*(16385:ℝ)^2)^2 := by norm_num
        simpa using mul_le_mul_of_nonneg_right h (show 0≤(A*n^(20*θ))^100 by positivity)
      _ ≤ _ := Nat.le_ceil _
  exact_mod_cast hcast

section Rank
variable {F : Type*} [Field F] [Module F G] [Module.Finite F G]

theorem auxiliary_pool (Delta P B : Finset G)
    {M C n ε θ η : ℝ} {m m2 : ℕ}
    (hn : 1≤n) (hθ : 0≤θ) (hη : 0<η) (hηmax : η≤1/36)
    (he : 0≤ε) (he6 : ε≤1/6) (heη : ε≤η)
    (hm2 : 0<m2) (hmη : 8/(m2:ℝ)≤η)
    (hδ : 100*(20*θ)*(2:ℝ)^m2≤η)
    (hN : budgetThreshold (2*auxiliaryConstant M C m) η m2≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hB : B.Nonempty) (hBP : B⊆P) (hPD : P⊆Delta)
    (hsparse : ∀ W : Submodule F G, 2*(finrank F W:ℝ)≤n →
      (((Delta.filter (·∈W)).card):ℝ)≤16*(finrank F W:ℝ)*n^(1+2*ε)) :
    ((PopularityScale.pool B (2*(2*densityBudget M C (n^θ) m)^2)).card:ℝ)≤
      1088*(poolConstant (2*auxiliaryConstant M C m) m2)^4*n^(1+24*η) := by
  let L := (2*densityBudget M C (n^θ) m)^2
  have hA : 1≤auxiliaryConstant M C m := by
    unfold auxiliaryConstant
    have h : 1≤densityBase M C m := le_max_left _ _
    linarith
  have hL : 0<L := Nat.pow_pos (Nat.mul_pos (by decide) (density_budget_envelope (M:=M) (C:=C) (m:=m) (Real.one_le_rpow hn hθ)).1)
  have hmax := auxiliary_ceiling (M:=M) (C:=C) (m:=m) hn hθ
  have hb := quantitative_pool (F:=F) Delta P B (M:=auxiliaryConstant M C m) (δ:=20*θ) (L:=L)
    hA hη hηmax he he6 heη (by positivity) hm2 hmη hδ hN hp hP hB hBP hPD hL hmax hsparse
  have hden : 2*L≤2*(64*L) := by omega
  have hthr : threshold B (64*L)≤threshold B L := by
    unfold threshold
    exact Nat.add_le_add_right (Nat.div_le_div_left hden (Nat.mul_pos (by decide) hL)) _
  have hsub : popular B (threshold B L)⊆popular B (threshold B (64*L)) :=
    fun e he=>mem_filter.mpr ⟨(mem_filter.mp he).1,hthr.trans (mem_filter.mp he).2⟩
  have hh : ((PopularityScale.pool B (2*L)).card:ℝ)≤((popular B (threshold B (64*L))).card:ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hh.trans hb

end Rank

def relativeBudget (M C n θ η : ℝ) (m m2 : ℕ) : ℕ :=
  ⌈(2*(densityBase M C m+1)*densityConstant M m*
    (1088*(poolConstant (2*auxiliaryConstant M C m) m2)^4))*n^(24*η)*(n^θ)^1128⌉₊

theorem relative_bound {M C n θ η : ℝ} {m m2 q k : ℕ}
    (hn : 1≤n) (hθ : 0≤θ) (hη : 0≤η) (hM : 1≤M)
    (hq : n≤densityConstant M m*(n^θ)^146*(q:ℝ))
    (hk : (k:ℝ)≤1088*(poolConstant (2*auxiliaryConstant M C m) m2)^4*n^(1+24*η)) :
    k*(2*densityBudget M C (n^θ) m)≤relativeBudget M C n θ η m m2*q := by
  let X := n^θ
  let L := densityBudget M C X m
  let D0 := densityConstant M m
  let K0 := 1088*(poolConstant (2*auxiliaryConstant M C m) m2)^4
  let A := 2*(densityBase M C m+1)*D0*K0
  have hn' : 0<n := by linarith
  have hM0 : 0≤M := by linarith
  have hX : 1≤X := Real.one_le_rpow hn hθ
  have hL := (density_budget_envelope (M:=M) (C:=C) (m:=m) hX).2
  have hK : (k:ℝ)≤K0*n*n^(24*η) := by
    have h := hk
    rw [Real.rpow_add hn',Real.rpow_one] at h
    simpa [K0,mul_assoc] using h
  have hA : 0≤A := by unfold A D0 K0 densityConstant; positivity [show 0≤densityBase M C m+1 by have h : 1≤densityBase M C m := le_max_left _ _; linarith]
  have hceil : A*n^(24*η)*X^1128≤(relativeBudget M C n θ η m m2:ℝ) := Nat.le_ceil _
  have hh : (k:ℝ)*(2*(L:ℝ))≤(relativeBudget M C n θ η m m2:ℝ)*(q:ℝ) := calc
    _ ≤ (K0*n*n^(24*η))*(2*((densityBase M C m+1)*X^982)) := by
      have hbase : 0≤densityBase M C m+1 := by have h : 1≤densityBase M C m := le_max_left _ _; linarith
      gcongr
    _ ≤ (K0*(D0*X^146*(q:ℝ))*n^(24*η))*(2*((densityBase M C m+1)*X^982)) := by
      have hbase : 0≤densityBase M C m+1 := by have h : 1≤densityBase M C m := le_max_left _ _; linarith
      gcongr
    _ = (A*n^(24*η)*X^1128)*(q:ℝ) := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hceil (by positivity)
  exact_mod_cast hh

section Extract
variable {F : Type*} [Field F] [Module F G] [Module.Finite F G] [Fintype G]

def extractionWitness (B D : Finset G) (s L u : ℕ) (M C n θ η : ℝ)
    (m m2 : ℕ) : Prop :=
  let K1 := popular B (threshold B (64*L))
  let K2 := SecondLevelBlockTransfer.second D K1 u
  let L2 := densityBudget M C (n^θ) m
  let R2 := relativeBudget M C n θ η m m2
  K2.Nonempty ∧ n≤densityConstant M m*(n^θ)^146*(K2.card:ℝ) ∧
  s*K2.card≤L2*SecondLevelExtraction.incidence B K2 ∧
  (PopularityScale.pool B (2*(2*L2)^2)).card*(2*L2)≤R2*K2.card ∧
  ∃ T⊆K2,∃ X⊆B,∃ Z⊆B,
    T⊆popular D u ∧ K2.card≤16*(2*L2)^3*T.card ∧
    (RestrictedGraphPaths.differences T).card≤131072*(2*(2*L2)^2)^6*R2^4*T.card ∧
    Z⊆X.biUnion (fun x=>SpectrumPieceExtraction.shift x T) ∧
    s≤4*L2*Z.card ∧ X.card*T.card≤4*L2*s ∧
    (∀ q∈T,threshold B L2≤rep B q)

theorem extract_whole (Delta P B D : Finset G) (H S : Finset (G × G))
    {s bins R b L u m m2 : ℕ} {M C n ε δ θ η Z : ℝ}
    (hn : 1≤n) (hθ : 0≤θ) (hη : 0<η) (hηmax : η≤1/36)
    (he : 0≤ε) (he6 : ε≤1/6) (heθ : ε≤θ) (heη : ε≤η)
    (hM : 1≤M) (hδ : 0≤δ) (hδθ : δ≤θ) (hZe : Z=M*n^δ)
    (hC : 0≤C) (hm2 : 0<m2) (hmη : 8/(m2:ℝ)≤η)
    (hδ2 : 100*(20*θ)*(2:ℝ)^m2≤η)
    (hN : budgetThreshold (2*auxiliaryConstant M C m) η m2≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hBP : B⊆P) (hPD : P⊆Delta) (hs : B.card=s) (hsp : 0<s)
    (hRb : (R:ℝ)≤16384*Z^23+1) (hbins : (bins:ℝ)≤Z)
    (hvfloor : n≤524288*Z^29*n^(3*ε)*(2:ℝ)^b)
    (hK : ((popular B (threshold B (64*L))).card:ℝ)≤1088*(poolConstant (2*M) m)^4*n^(1+24*θ))
    (hUniverse : ((SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) u).card:ℝ)≤
      universeConstant M C m*n*(n^θ)^836)
    (hsel : wholeSelected P B D H S s bins R b L Z u)
    (hsparse : ∀ W : Submodule F G, 2*(finrank F W:ℝ)≤n →
      (((Delta.filter (·∈W)).card):ℝ)≤16*(finrank F W:ℝ)*n^(1+2*ε)) :
    extractionWitness B D s L u M C n θ η m m2 := by
  let K1 := popular B (threshold B (64*L))
  let K2 := SecondLevelBlockTransfer.second D K1 u
  let L2 := densityBudget M C (n^θ) m
  let R2 := relativeBudget M C n θ η m m2
  let i := SecondLevelExtraction.incidence B K2
  obtain ⟨hCB,hCne,hsize,d,hrows,p,E,hp',hE,hpScale,hEfloor,hmin,hselected,hscale⟩ := hsel
  obtain ⟨J,hJC,pieces,hJ,hP',hdis,hU,hcount,huEq,hm,hlocal,hbound,ht,htbound,hkeep,hK2,
    htransfer,hNorm,hK2ne,hKpos,hEinc,hEsize,hthreshold⟩ := hselected
  have hB : B.Nonempty := card_pos.mp (hs.symm ▸ hsp)
  have hi : i≤s*K2.card := calc
    _ ≤∑ _q∈K2,B.card := sum_le_sum fun q _=>rep_le B q
    _ = _ := by simp [hs,mul_comm]
  have hvfloor' : n≤524288*Z^29*n^(3*ε)*(((2:ℕ)^b:ℕ):ℝ) := by simpa using hvfloor
  obtain ⟨hq,hInc⟩ := local_density hn hθ he heθ hM hδ hδθ hZe hC hsp hRb hbins hvfloor'
    hpScale hEfloor hEinc hi hK hUniverse
  have hpool := auxiliary_pool (F:=F) Delta P B hn hθ hη hηmax he he6 heη hm2 hmη hδ2 hN hp hP
    hB hBP hPD hsparse
  have hrel := relative_bound hn hθ hη.le hM hq hpool
  have hL2pos : 0<L2 := (density_budget_envelope (M:=M) (C:=C) (m:=m) (Real.one_le_rpow hn hθ)).1
  have hInc' : B.card*K2.card≤L2*i := by rw [hs]; exact hInc
  obtain ⟨T,hT,X,hX,Z',hZ,hpop,hTsize,hdiff,hcover,hmass,hcenters,hpopB⟩ :=
    SecondLevelExtraction.extract_actual_second B D K1 ht hB hK2ne hL2pos hInc' hrel
  rw [hs] at hmass hcenters
  exact ⟨hK2ne,hq,hInc,hrel,T,hT,X,hX,Z',hZ,hpop,hTsize,hdiff,hcover,hmass,hcenters,hpopB⟩

end Extract

open Finset Module SpectrumRankBudget SpectrumRankLocalCover
open SpectrumRestrictedGraph MixedEnergyGraph
open Finset Module SpectrumRankBudget SpectrumRankLocalCover SpectrumComityScale
open SpectrumLocalComity SpectrumLocalOverlapTrim SpectrumFixedAnchor
open SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDisjointBlocks SpectrumBlockScale SpectrumCommonDisplacements
open SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumRestrictedGraph SpectrumColumnExtraction RestrictedGraphPaths
open SpectrumLocalSpan SpectrumCommonLabels
open SpectrumCommonMixedEnergy






open SpectrumAllAnchors SpectrumCommonSecondLevel
section Source
variable {G 𝔽 : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field 𝔽] [Module 𝔽 G] [Module.Finite 𝔽 G]

theorem source_second_extraction {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (hT : 128≤T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hPlo : n^3≤5*(P.card:ℝ))
    (hsmall : ε*(324+18*(charge T:ℝ))≤1/4)
    (hN : diagonalThreshold T ε C U≤n)
    (hNheight : heightThreshold T ε C U≤n)
    (h4 : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
    (hPD : P⊆Delta)
    {steps : ℕ} {θ : ℝ}
    (hsteps : 0<steps) (hθ : 0<θ) (hθmax : θ≤1/464)
    (he6 : ε≤1/6) (heθ : ε≤θ) (hmθ : 8/(steps:ℝ)≤θ)
    (hδ : 0≤lossExponent T ε)
    (hδθ : 100*lossExponent T ε*(2:ℝ)^steps≤θ)
    (hNrank : budgetThreshold (lossConstant T ε C U) θ steps≤n)
    (hNnew : budgetThreshold (2*lossConstant T ε C U) θ steps≤n)
    {η : ℝ} {m2 : ℕ} (hη : 0<η) (hηmax : η≤1/36) (heη : ε≤η)
    (hm2 : 0<m2) (hmη : 8/(m2:ℝ)≤η)
    (hδ2 : 100*(20*θ)*(2:ℝ)^m2≤η)
    (hNaux : budgetThreshold (2*auxiliaryConstant (lossConstant T ε C U) C steps) η m2≤n)
    (hNspan : spanThreshold (lossConstant T ε C U) θ steps≤n)
    (hsparse : ∀ W : Submodule 𝔽 G, 2*(finrank 𝔽 W:ℝ)≤n →
      (((Delta.filter (·∈W)).card):ℝ)≤16*(finrank 𝔽 W:ℝ)*n^(1+2*ε))
    {us : List (TrimmedPiece P T n ε C U)} {Rend : Finset G}
    (trace : TrimTrace P T n ε C U P us Rend) :
    let M := lossConstant T ε C U
    let Nspan := spanBudget P (lossConstant T ε C U) n θ steps
    let Nrank := rankBudget P (scaleCeiling (lossZ T n ε C U)) (growth n steps) steps
    (Nspan:ℝ)≤n^(232*θ) ∧ 2*(Nspan:ℝ)≤n ∧
    (Nrank:ℝ)≤n^(18*θ) ∧ 2*(Nrank:ℝ)≤n ∧
    relativeLoss (maxPoolLoss (scaleCeiling (lossZ T n ε C U)) steps)
      Nrank n ε (lossZ T n ε C U)≤relativeConstant (lossConstant T ε C U) steps*n^(56*θ) ∧
    ∃ j∈range (bucketCount P), ∃ l∈range (bucketCount P),
      ∃ k∈range (bucketCount P), ∃ b∈range (bucketCount P),
      let ws := trimHeightGroup us j
      let W := trimEdgeUnion ws
      let F := selectedEdges W l
      let H := offEdges F
      let bs := ws.map fun u => u.vertices
      let S := overlapClass P H k
      let R := trimRatio (2^l) (2^k)
      let s := targetSize n ε C T j
      let vs := selectedBlocks P H S R b bs
      let Z := lossZ T n ε C U
      let L := graphLoss R (bucketCount P) Z
      let Q := maxPoolLoss ⌈(1024*(16385:ℝ)^2)^2*Z^100⌉₊ steps
      let Wloss := relativeLoss Q Nrank n ε Z
      (R:ℝ)≤16384*Z^23+1 ∧ 0<L ∧ L≤⌈(1024*(16385:ℝ)^2)^2*Z^100⌉₊ ∧
      1≤Z ∧ (bucketCount P:ℝ)≤Z ∧ (P.card:ℝ)*s≤2*Z*(H.card:ℝ) ∧
      bs.length*s≤P.card ∧ n≤524288*Z^29*n^(3*ε)*(2:ℝ)^b ∧ 0<vs.length ∧
      vs.Pairwise (fun B C => Disjoint B C) ∧
      H.card^2≤16*(bucketCount P)^2*P.card*vs.length*s^3 ∧
      n*((labels H).card:ℝ)≤Z^3*(s:ℝ)^2 ∧
      (∀ B∈vs,(s:ℝ)^3≤256*Z^2*(bucketCount P:ℝ)^2*(2:ℝ)^b*((localClass P H S R b B).card:ℝ)) ∧
      (let I := vs.toFinset
       let Q := fun B => localClass P H S R b B
       let V := labels H
       let t := commonThreshold I Q V (2*R*s)
       let D := commonPool I Q V t
       I.Nonempty ∧ D.Nonempty ∧ D⊆V ∧ 0<t ∧
       (∀ d∈D,t≤occurrence I Q d) ∧
       pairMass I Q≤2*pairMass I (fun B=>retainPairs (Q B) D) ∧
       n*(I.card:ℝ)≤2048*(R:ℝ)*Z^5*(bucketCount P:ℝ)^2*(2:ℝ)^b*(t:ℝ)) ∧
      (let I := vs.toFinset
       let Q := fun B => localClass P H S R b B
       let V := labels H
       let t := commonThreshold I Q V (2*R*s)
       let D := commonPool I Q V t
       let Q' := fun B=>retainPairs (Q B) D
       let J := heavyBlocks I (fun B=>(Q' B).card) (pairMass I Q)
       J.Nonempty ∧ J⊆I ∧ pairMass I Q≤4*pairMass J Q' ∧
       (I.card:ℝ)≤1024*Z^2*(bucketCount P:ℝ)^2*(J.card:ℝ) ∧
       (∀ B∈J,wholeWitness P B D H S s (bucketCount P) R b L Z) ∧
       (let Kcap := 1088*(poolConstant (2*M) steps)^4*n^(1+24*θ)
        let F := 524288*Z^29*n^(3*ε)
        let W := 2048*Z^2*(bucketCount P:ℝ)^2
        ∃ u : ℕ,0<u ∧
          ((popular D u).card:ℝ)≤C*(firstConstant M)^4*(secondConstant M steps)^2*n*(n^θ)^836 ∧
          (s:ℝ)^2≤secondConstant M steps*n*(n^θ)^335*(u:ℝ) ∧
          (s:ℝ)^2*n≤thresholdFactor R W Kcap F n*u ∧
          (popular D u).card*u^2*(t*2^b)^4≤E8 P ∧
          ∃ uB : Finset G → ℕ,(∃ B∈J,uB B=u) ∧
          ∀ B∈J,u≤uB B ∧
            SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)⊆popular D u ∧
            wholeSelected P B D H S s (bucketCount P) R b L Z (uB B) ∧
            extractionWitness B D s L (uB B) M C n θ η steps m2) ∧
       (∀ d∈D,t*2^b≤rep P d) ∧
       ∃ u : ℕ,0<u ∧ (popular D u).card*u^2*(t*2^b)^4≤E8 P ∧
         ∃ uB : Finset G → ℕ, (∃ B∈J,uB B=u) ∧
         ∀ B∈J,u≤uB B ∧
           SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)⊆popular D u ∧
           blockAt P B D H (Q' B) R b s L (bucketCount P) steps M n θ Z (uB B)) ∧
      ∀ B∈vs, ∃ d a : G, ∃ Y : Finset G, ∃ v : G, ∃ T K X D : Finset G,
        let A := graphAnchor B (localGraph H B) d
        let t := MixedEnergyGraph.threshold B L
        let G' := MixedEnergyGraph.good B A t
        A⊆B ∧ B⊆P ∧ B.card=s ∧
        a∈A ∧ 2^b≤A.card ∧ A.card≤2*R*2^b ∧
        (s:ℝ)≤512*(R:ℝ)*(bucketCount P:ℝ)^2*Z^2*Y.card ∧
        s*A.card^2≤L*MixedEnergyGraph.energy B A ∧
        A.card^2≤2*L*G'.card ∧ G'⊆A ×ˢ A ∧
        (G'.image MixedEnergyGraph.diff)⊆MixedEnergyGraph.popular B t ∧
        (MixedEnergyGraph.popular B t).card≤2*L*s ∧
        v∈A ∧ T⊆A ∧
        K=SpectrumPieceExtraction.shift (-v) T ∧ K.card=T.card ∧
        (∀ x∈T,(x,v)∈G') ∧ K⊆G'.image MixedEnergyGraph.diff ∧ K⊆MixedEnergyGraph.popular B t ∧
        A.card≤16*L*K.card ∧
        A.card^3*(differences K).card≤16384*(2*L)^5*(G'.image MixedEnergyGraph.diff).card^4 ∧
        A.card^3*(differences K).card≤16384*(2*L)^5*(2*L*s)^4 ∧
        (G'.image MixedEnergyGraph.diff).card≤64*Q^4*Nrank*sourceCap n ε ∧
        ((G'.image MixedEnergyGraph.diff).card:ℝ)≤Wloss*(A.card:ℝ) ∧
        ((differences K).card:ℝ)≤131072*(2*(L:ℝ))^6*Wloss^4*(K.card:ℝ) ∧
        (∀ q∈K,q∈Submodule.span 𝔽 (K : Set G)) ∧
        finrank 𝔽 (Submodule.span 𝔽 (K : Set G))<Nspan ∧
        finrank 𝔽 ↥(Submodule.span 𝔽 (K : Set G) ⊔ Submodule.span 𝔽 ({v} : Set G) : Submodule 𝔽 G)≤Nspan ∧
        T⊆Delta.filter (·∈(Submodule.span 𝔽 (K : Set G) ⊔ Submodule.span 𝔽 ({v} : Set G))) ∧
        (K.card:ℝ)≤16*n^(1+234*θ) ∧
        (A.card:ℝ)≤256*ceilingConstant M*n^(1+235*θ) ∧
        X⊆B ∧ D⊆B ∧ D⊆X.biUnion (fun x=>SpectrumPieceExtraction.shift x K) ∧
        s≤4*L*D.card ∧ X.card*K.card≤4*L*s ∧
        (∀ y∈D,∃ x∈X,y-x∈Submodule.span 𝔽 (K : Set G)) ∧
        ∀ e∈Y,(d,e)∈localClass P H S R b B ∧ a-e∈B ∧ (a,a-e)∈H := by
  obtain ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,hheavy,hlocal⟩ :=
    source_universe_scale (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNnew hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,?_,hlocal⟩
  let ws := trimHeightGroup us j
  let H := offEdges (selectedEdges (trimEdgeUnion ws) l)
  let bs := ws.map fun u=>u.vertices
  let S := overlapClass P H k
  let R := trimRatio (2^l) (2^k)
  let s := targetSize n ε C T j
  let Z := lossZ T n ε C U
  let L := graphLoss R (bucketCount P) Z
  let vs := selectedBlocks P H S R b bs
  let I := vs.toFinset
  let Q := fun B=>localClass P H S R b B
  let V := labels H
  let t := commonThreshold I Q V (2*R*s)
  let D := commonPool I Q V t
  let Q' := fun B=>retainPairs (Q B) D
  let J := heavyBlocks I (fun B=>(Q' B).card) (pairMass I Q)
  let M := lossConstant T ε C U
  let δ := lossExponent T ε
  have hM : 1≤M := source_constant_ge_one (T:=T) he hC hU
  have hδθ' : δ≤θ := by
    have htwo : 1≤(2:ℝ)^steps := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_left htwo hδ
    have hh' : δ≤100*δ*(2:ℝ)^steps := by nlinarith only [hh,hδ]
    exact hh'.trans hδθ
  obtain ⟨hJ,hJI,hJM,hJcount,hwide,hcommon2,hfirst,hOld⟩ := hheavy
  refine ⟨hJ,hJI,hJM,hJcount,hwide,?_,hfirst,hOld⟩
  obtain ⟨u,hu,hUniverse,hscale,hthreshold,hE8,uB,huB,hallB⟩ := hcommon2
  obtain ⟨uold,huOld,hOldUniverse,uOldB,huOldB,hOld⟩ := hOld
  refine ⟨u,hu,hUniverse,hscale,hthreshold,hE8,uB,huB,?_⟩
  intro B hB
  obtain ⟨hle,hK2,hsel⟩ := hallB B hB
  refine ⟨hle,hK2,hsel,?_⟩
  obtain ⟨_,_,hAt⟩ := hOld B hB
  have hBP := hAt.1
  have hs := hAt.2.1
  have hK1 := hAt.2.2.1
  change B.card=s at hs
  have hBne : B.Nonempty := (hwide B hB).2.1.mono (hwide B hB).1
  have hsp : 0<s := hs ▸ card_pos.mpr hBne
  have hu2 : ((SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)).card:ℝ)≤
      universeConstant M C steps*n*(n^θ)^836 := by
    have hc : ((SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)).card:ℝ)≤
        ((popular D u).card:ℝ) := by exact_mod_cast card_le_card hK2
    exact hc.trans hUniverse
  exact extract_whole (F:=𝔽) Delta P B D H S hn hθ.le hη hηmax he.le he6 heθ heη hM hδ hδθ'
    rfl hC hm2 hmη hδ2 hNaux hp hP hBP hPD hs hsp hR hJZ hbFloor hK1 hu2 hsel hsparse

/-- The second rank orbit has a fixed independent horizon chosen
before the first orbit's small loss. This avoids a circular exponent
condition in which increasing a horizon also increases its own loss. -/
theorem choose_nested_horizons {η : ℝ} (hη : 0<η) :
    ∃ m2 : ℕ, ∃ θ : ℝ, ∃ m T : ℕ, ∃ ε₀ : ℝ,
      0<m2 ∧ 8/(m2:ℝ)≤η ∧ 0<θ ∧ θ≤1/464 ∧ θ≤η ∧
      100*(20*θ)*(2:ℝ)^m2≤η ∧
      0<m ∧ 128≤T ∧ 0<ε₀ ∧ 8/(m:ℝ)≤θ ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ →
        ε≤1/6 ∧ ε≤θ ∧ ε≤η ∧ ε*(324+18*(charge T:ℝ))≤1/4 ∧
        0≤lossExponent T ε ∧ 100*lossExponent T ε*(2:ℝ)^m≤θ := by
  obtain ⟨m2,T2,e2,hm2,hT2,he2,hmη,hunused⟩ := choose_horizons hη
  let θ := min (1/464:ℝ) (min η (η/(2000*(2:ℝ)^m2)))
  have hpos : 0<θ := lt_min (by norm_num) (lt_min hη (by positivity))
  have hθmax : θ≤1/464 := min_le_left _ _
  have hθη : θ≤η := (min_le_right _ _).trans (min_le_left _ _)
  have hθbudget : θ≤η/(2000*(2:ℝ)^m2) := (min_le_right _ _).trans (min_le_right _ _)
  have hgate : 100*(20*θ)*(2:ℝ)^m2≤η := by
    have hh := (le_div_iff₀ (by positivity : 0<2000*(2:ℝ)^m2)).mp hθbudget
    nlinarith only [hh]
  obtain ⟨m,T,ε₀,hm,hT,hε,hmθ,hεgate⟩ := choose_horizons hpos
  refine ⟨m2,θ,m,T,ε₀,hm2,hmη,hpos,hθmax,hθη,hgate,hm,hT,hε,hmθ,?_⟩
  intro ε he hle
  obtain ⟨he6,heθ,hsmall,hδ,hδθ⟩ := hεgate ε he hle
  exact ⟨he6,heθ,heθ.trans hθη,hsmall,hδ,hδθ⟩

#print axioms choose_nested_horizons
#print axioms source_second_extraction
end Source

#print axioms extract_whole
#print axioms density_budget_envelope
#print axioms auxiliary_ceiling
#print axioms auxiliary_pool
#print axioms relative_bound
#print axioms incidence_scale
#print axioms density_envelope
#print axioms local_density
end SpectrumSecondDensity
