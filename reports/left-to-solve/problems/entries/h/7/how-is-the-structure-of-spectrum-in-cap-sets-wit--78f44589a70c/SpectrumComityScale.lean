import SpectrumLocalComity

/-! Derive the second-comity height using an explicit common loss Z.
Then recover the exact mass in each original disjoint block (the
finite identity underlying Bateman–Katz equation (6.5)). -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDenseBlock SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumLocalComity
namespace SpectrumComityScale
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def vertexUnion : List (Finset G) → Finset G
  | [] => ∅
  | B::bs => B ∪ vertexUnion bs

omit [AddCommGroup G] [Fintype G] in
theorem vertex_union_mem (bs : List (Finset G)) (a : G) :
    a∈vertexUnion bs ↔ ∃ B∈bs,a∈B := by
  induction bs with
  | nil => simp [vertexUnion]
  | cons B bs ih =>
    rw [vertexUnion,mem_union,ih]
    constructor
    · rintro (ha|⟨C,hC,ha⟩)
      · exact ⟨B,List.mem_cons_self,ha⟩
      · exact ⟨C,List.mem_cons_of_mem _ hC,ha⟩
    · rintro ⟨C,hC,ha⟩
      rcases List.mem_cons.mp hC with rfl|hC
      · exact Or.inl ha
      · exact Or.inr ⟨C,hC,ha⟩

omit [AddCommGroup G] [Fintype G] in
theorem vertex_card (bs : List (Finset G)) (h : bs.Pairwise fun B C => Disjoint B C)
    (s : ℕ) (hs : ∀ B∈bs,B.card=s) :
    (vertexUnion bs).card=bs.length*s := by
  induction bs with
  | nil => simp [vertexUnion]
  | cons B bs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    have hd : Disjoint B (vertexUnion bs) := by
      rw [disjoint_left]
      intro a ha hb
      obtain ⟨C,hC,hac⟩ := (vertex_union_mem bs a).mp hb
      exact (disjoint_left.mp (hhead C hC)) ha hac
    rw [vertexUnion,card_union_of_disjoint hd,ih htail (fun C hc => hs C (List.mem_cons_of_mem _ hc)),
      hs B List.mem_cons_self]
    simp [Nat.add_mul,add_comm]

omit [AddCommGroup G] [Fintype G] in
theorem vertex_budget (P : Finset G) (bs : List (Finset G))
    (h : bs.Pairwise fun B C => Disjoint B C) (hP : ∀ B∈bs,B⊆P)
    (s : ℕ) (hs : ∀ B∈bs,B.card=s) :
    bs.length*s≤P.card := by
  rw [←vertex_card bs h s hs]
  apply card_le_card
  intro a ha
  obtain ⟨B,hB,ha'⟩ := (vertex_union_mem bs a).mp ha
  exact hP B hB ha'

omit [AddCommGroup G] [Fintype G] in
theorem intersection_split (A : Finset G) (bs : List (Finset G))
    (h : bs.Pairwise fun B C => Disjoint B C) :
    (A∩vertexUnion bs).card=(bs.map fun B => (A∩B).card).sum := by
  induction bs with
  | nil => simp [vertexUnion]
  | cons B bs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    have hd : Disjoint (A∩B) (A∩vertexUnion bs) := by
      rw [disjoint_left]
      intro a ha hb
      obtain ⟨C,hC,hac⟩ := (vertex_union_mem bs a).mp (mem_inter.mp hb).2
      exact (disjoint_left.mp (hhead C hC)) (mem_inter.mp ha).2 hac
    rw [vertexUnion,inter_union_distrib_left,card_union_of_disjoint hd,ih htail]
    rfl

omit [Fintype G] in
theorem common_in_blocks (P : Finset G) (H : Finset (G × G)) (bs : List (Finset G))
    (hH : H⊆pairUnion bs) (d e : G) :
    graphCommon P H d e⊆vertexUnion bs := by
  intro a ha
  have hp := hH (mem_filter.mp (mem_inter.mp ha).1).2
  obtain ⟨B,hB,h1,_⟩ := (pair_union_mem bs (a,a-d)).mp hp
  exact (vertex_union_mem bs a).mpr ⟨B,hB,h1⟩

/-- Every shared anchor has one original block label. -/
theorem common_split (P : Finset G) (H : Finset (G × G)) (bs : List (Finset G))
    (h : bs.Pairwise fun B C => Disjoint B C) (hH : H⊆pairUnion bs) (d e : G) :
    (graphCommon P H d e).card=
      (bs.map fun B => (graphCommon P H d e∩B).card).sum := by
  rw [←intersection_split _ bs h,inter_eq_left.mpr (common_in_blocks P H bs hH d e)]

def blockMass (P : Finset G) (H S : Finset (G × G)) (B : Finset G) :=
  ∑ p∈S,(graphCommon P H p.1 p.2∩B).card

/-- Equation (6.5) as an exact finite sum over the original block list;
no selected pair or anchor is counted twice. -/
theorem mass_split (P : Finset G) (H S : Finset (G × G)) (bs : List (Finset G))
    (h : bs.Pairwise fun B C => Disjoint B C) (hH : H⊆pairUnion bs) :
    (∑ p∈S,count P H p)=(bs.map fun B => blockMass P H S B).sum := by
  have hs : ∀ p∈S,count P H p=(bs.map fun B => (graphCommon P H p.1 p.2∩B).card).sum :=
    fun p _ => common_split P H bs h hH p.1 p.2
  rw [sum_congr rfl hs]
  clear hs hH h
  induction bs with
  | nil => simp [blockMass]
  | cons B bs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [sum_add_distrib,ih]
    rfl

section Scale
/-- Actual dyadic difference height remains comparable to the original
height after a common source-scale loss. -/
theorem difference_height {n Z p s r F S t : ℝ}
    (hn : 0<n) (hZ : 1≤Z)
    (hp : 0≤p) (hs : 0≤s) (hr : 0≤r) (hF : 0≤F) (hS : 0≤S) (ht : 0≤t)
    (hplo : n^3≤Z*p) (hsize : n^4≤Z*r*s) (hmass : p*s≤Z*F)
    (hpool : r^2*S≤Z*n^7) (hband : F≤2*t*S) :
    r≤2*Z^4*t := by
  have hZ0 : 0≤Z := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0<n^7)
  calc
    r*n^7 = r*(n^3*n^4) := by ring
    _ ≤ r*((Z*p)*(Z*r*s)) := by gcongr
    _ = Z^2*r^2*(p*s) := by ring
    _ ≤ Z^2*r^2*(Z*F) := by gcongr
    _ ≤ Z^2*r^2*(Z*(2*t*S)) := by gcongr
    _ = (2*Z^3*t)*(r^2*S) := by ring
    _ ≤ (2*Z^3*t)*(Z*n^7) := by gcongr
    _ = (2*Z^4*t)*n^7 := by ring

/-- The common-anchor height cannot be substantially smaller than
the original height, using the same block-product capacity. -/
theorem overlap_height {n Z p s r F G K J t q E : ℝ}
    (hn : 0<n) (hZ : 1≤Z) (hp : 0<p) (hs : 0<s)
    (hr : 0≤r) (hG : 0≤G) (hK : 0≤K) (hJ : 0≤J)
    (ht : 0≤t) (hq : 0≤q) (hE : 0≤E)
    (hplo : n^3≤Z*p) (hsize : n^4≤Z*r*s)
    (hmass : p*s≤Z*F) (hhalf : F≤2*G)
    (hKp : K*s≤p) (hJZ : J≤Z) (hEZ : E≤Z*n^15)
    (htscale : r≤2*Z^4*t)
    (henergy : t^4*G^4≤16*J^2*q*p^2*(K*s^2)*E) :
    r≤4096*Z^27*q ∧ t≤2048*Z^23*q := by
  have hZ0 : 0≤Z := by linarith
  have hGmass : p*s≤2*Z*G := by
    calc
      _ ≤ Z*F := hmass
      _ ≤ Z*(2*G) := by gcongr
      _ = _ := by ring
  have hmix : t^4*p*s^3≤256*Z^7*q*n^15 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<p^3*s)
    calc
      _ = t^4*(p*s)^4 := by ring
      _ ≤ t^4*(2*Z*G)^4 := by gcongr
      _ = 16*Z^4*(t^4*G^4) := by ring
      _ ≤ 16*Z^4*(16*J^2*q*p^2*(K*s^2)*E) := by gcongr
      _ = 256*Z^4*J^2*q*p^2*(K*s)*s*E := by ring
      _ ≤ 256*Z^4*Z^2*q*p^2*p*s*(Z*n^15) := by gcongr
      _ = _ := by ring
  refine ⟨?_,?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0<n^15)
    calc
      _ = r*(n^3*(n^4)^3) := by ring
      _ ≤ r*((Z*p)*(Z*r*s)^3) := by gcongr
      _ = Z^4*p*r^4*s^3 := by ring
      _ ≤ Z^4*p*(2*Z^4*t)^4*s^3 := by gcongr
      _ = 16*Z^20*(t^4*p*s^3) := by ring
      _ ≤ 16*Z^20*(256*Z^7*q*n^15) := by gcongr
      _ = _ := by ring
  · have hsize' : n^4≤2*Z^5*t*s := by
      calc
        _ ≤ Z*r*s := hsize
        _ ≤ Z*(2*Z^4*t)*s := by gcongr
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ (by positivity : 0<n^15)
    calc
      _ = t*(n^3*(n^4)^3) := by ring
      _ ≤ t*((Z*p)*(2*Z^5*t*s)^3) := by gcongr
      _ = 8*Z^16*(t^4*p*s^3) := by ring
      _ ≤ 8*Z^16*(256*Z^7*q*n^15) := by gcongr
      _ = _ := by ring


theorem large_graph_gate {Z p s F G : ℝ}
    (hZ : 0<Z) (hp : 0≤p) (hlarge : 4*Z≤s)
    (hmass : p*s≤Z*F) (hhalf : F≤2*G) :
    2*p≤G := by
  apply le_of_mul_le_mul_left _ hZ
  have hh := mul_le_mul_of_nonneg_left hlarge hp
  have hF := mul_le_mul_of_nonneg_left hhalf hZ.le
  nlinarith only [hh,hF,hmass]
end Scale

def lossExponent (T : ℕ) (ε : ℝ) : ℝ :=
  2*upperExponent T ε+(charge T+48:ℝ)*ε

def lossConstant (T : ℕ) (ε C U : ℝ) : ℝ :=
  1+5+binConstant ε+
    1024*(binConstant ε)^3/retainedConstant ε C T+
    80*coefficient ε C U*(256*(binConstant ε)^2)/(retainedConstant ε C T)^4+
    16*(coefficient ε C U)^2*(256*(binConstant ε)^2)^2*U/(retainedConstant ε C T)^8+C

def lossZ (T : ℕ) (n ε C U : ℝ) : ℝ :=
  lossConstant T ε C U*n^(lossExponent T ε)

set_option maxHeartbeats 1000000 in
/-- All actual source envelopes fit one common power loss. -/
theorem loss_envelopes (P : Finset G) {T j : ℕ} {n ε C U : ℝ} {s F S : ℝ}
    (hT : 0<T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hPlo : n^3≤5*(P.card:ℝ)) (hs : 0≤s) (hF : 0≤F) (hS : 0≤S)
    (hsize : retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)≤
      1024*(binConstant ε)^3*(2:ℝ)^j*s)
    (hmass : (retainedConstant ε C T)^4*(P.card:ℝ)*s≤
      80*coefficient ε C U*factor P n ε T*(bucketCount P:ℝ)^2*F)
    (hpool : ((2:ℝ)^j*(retainedConstant ε C T)^4)^2*S≤
      (4*coefficient ε C U*factor P n ε T)^2*(E4 P:ℝ))
    (h4 : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    let Z := lossZ T n ε C U
    1≤Z ∧ n^3≤Z*(P.card:ℝ) ∧ n^4≤Z*(2:ℝ)^j*s ∧
    (P.card:ℝ)*s≤Z*F ∧ ((2:ℝ)^j)^2*S≤Z*n^7 ∧
    (bucketCount P:ℝ)≤Z ∧ (E8 P:ℝ)≤Z*n^15 := by
  let a := retainedConstant ε C T
  let A := binConstant ε
  let c := coefficient ε C U
  let v := 256*A^2
  let δ := lossExponent T ε
  let M := lossConstant T ε C U
  let Z := lossZ T n ε C U
  have hn0 : 0<n := by linarith
  have ha : 0<a := retained_pos he
  have hA : 0<A := binConstant_pos he
  have hc : 0≤c := by dsimp [c,coefficient]; positivity
  have hf : 0≤factor P n ε T := by unfold factor; positivity
  have hv : 0≤v := by dsimp [v]; positivity
  have hu : 0≤upperExponent T ε := by unfold upperExponent; positivity
  have hch : 0≤(charge T:ℝ) := by positivity
  have hδ : 0≤δ := by dsimp [δ,lossExponent]; positivity
  have hδsize : (charge T+6:ℝ)*ε≤δ := by dsimp [δ,lossExponent]; nlinarith
  have hδupper : upperExponent T ε≤δ := by dsimp [δ,lossExponent]; nlinarith
  have hδpool : 2*upperExponent T ε+12*ε≤δ := by dsimp [δ,lossExponent]; nlinarith
  have hδ8 : 30*ε≤δ := by dsimp [δ,lossExponent]; nlinarith
  have hδε : ε≤δ := by dsimp [δ,lossExponent]; nlinarith
  have hM5 : 5≤M := by
    dsimp [M,lossConstant]
    have h1 : 0≤1024*A^3/a := by positivity
    have h2 : 0≤80*c*v/a^4 := by positivity
    have h3 : 0≤16*c^2*v^2*U/a^8 := by positivity
    change 5≤1+5+A+1024*A^3/a+80*c*v/a^4+16*c^2*v^2*U/a^8+C
    linarith
  have hM1 : 1≤M := by linarith
  have hMA : A≤M := by
    change A≤1+5+A+1024*A^3/a+80*c*v/a^4+16*c^2*v^2*U/a^8+C
    have h1 : 0≤1024*A^3/a := by positivity
    have h2 : 0≤80*c*v/a^4 := by positivity
    have h3 : 0≤16*c^2*v^2*U/a^8 := by positivity
    linarith
  have hMsize : 1024*A^3/a≤M := by
    change 1024*A^3/a≤1+5+A+1024*A^3/a+80*c*v/a^4+16*c^2*v^2*U/a^8+C
    have h2 : 0≤80*c*v/a^4 := by positivity
    have h3 : 0≤16*c^2*v^2*U/a^8 := by positivity
    linarith
  have hMmass : 80*c*v/a^4≤M := by
    change 80*c*v/a^4≤1+5+A+1024*A^3/a+80*c*v/a^4+16*c^2*v^2*U/a^8+C
    have h1 : 0≤1024*A^3/a := by positivity
    have h3 : 0≤16*c^2*v^2*U/a^8 := by positivity
    linarith
  have hMpool : 16*c^2*v^2*U/a^8≤M := by
    change 16*c^2*v^2*U/a^8≤1+5+A+1024*A^3/a+80*c*v/a^4+16*c^2*v^2*U/a^8+C
    have h1 : 0≤1024*A^3/a := by positivity
    have h2 : 0≤80*c*v/a^4 := by positivity
    linarith
  have hMC : C≤M := by
    change C≤1+5+A+1024*A^3/a+80*c*v/a^4+16*c^2*v^2*U/a^8+C
    have h1 : 0≤1024*A^3/a := by positivity
    have h2 : 0≤80*c*v/a^4 := by positivity
    have h3 : 0≤16*c^2*v^2*U/a^8 := by positivity
    linarith
  have comp (x e : ℝ) (h0 : 0≤x) (hx : x≤M) (hE : e≤δ) : x*n^e≤Z := by
    change x*n^e≤M*n^δ
    exact mul_le_mul hx (Real.rpow_le_rpow_of_exponent_le hn hE) (by positivity) (by linarith)
  have hZ1 : 1≤Z := by simpa using comp 1 0 (by norm_num) hM1 hδ
  have hZ5 : 5≤Z := by simpa using comp 5 0 (by norm_num) hM5 hδ
  have hfb : factor P n ε T*(bucketCount P:ℝ)^2≤v*n^(upperExponent T ε) :=
    factor_bins_bound P hT hn he hp hP
  have hJ1 : (1:ℝ)≤bucketCount P := by exact_mod_cast (show 1≤bucketCount P by unfold bucketCount; omega)
  have hfu : factor P n ε T≤v*n^(upperExponent T ε) :=
    (calc
      _ ≤ factor P n ε T*(bucketCount P:ℝ)^2 := by
        have hh : (1:ℝ)≤(bucketCount P:ℝ)^2 := by nlinarith
        simpa using mul_le_mul_of_nonneg_left hh hf
      _ ≤ _ := hfb)
  have hsizeZ : n^4≤Z*(2:ℝ)^j*s := by
    apply le_of_mul_le_mul_left _ ha
    have heq : n^4=n^(4-(charge T+6:ℝ)*ε)*n^((charge T+6:ℝ)*ε) := by
      rw [←Real.rpow_add hn0]
      rw [←Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have hcoef := comp (1024*A^3/a) ((charge T+6:ℝ)*ε) (by positivity) hMsize hδsize
    calc
      _ = (a*n^(4-(charge T+6:ℝ)*ε))*n^((charge T+6:ℝ)*ε) := by rw [heq]; ring
      _ ≤ (1024*A^3*(2:ℝ)^j*s)*n^((charge T+6:ℝ)*ε) := by gcongr
      _ = a*((1024*A^3/a)*n^((charge T+6:ℝ)*ε))*((2:ℝ)^j*s) := by field_simp [ne_of_gt ha] <;> ring
      _ ≤ a*Z*((2:ℝ)^j*s) := by gcongr
      _ = _ := by ring
  have hmassZ : (P.card:ℝ)*s≤Z*F := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<a^4)
    have hcoef := comp (80*c*v/a^4) (upperExponent T ε) (by positivity) hMmass hδupper
    calc
      _ = a^4*(P.card:ℝ)*s := by ring
      _ ≤ 80*c*factor P n ε T*(bucketCount P:ℝ)^2*F := hmass
      _ = (80*c)*(factor P n ε T*(bucketCount P:ℝ)^2)*F := by ring
      _ ≤ (80*c)*(v*n^(upperExponent T ε))*F := by gcongr
      _ = a^4*((80*c*v/a^4)*n^(upperExponent T ε))*F := by field_simp [ne_of_gt ha] <;> ring
      _ ≤ a^4*Z*F := by gcongr
      _ = _ := by ring
  have hpoolZ : ((2:ℝ)^j)^2*S≤Z*n^7 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<a^8)
    have hcoef := comp (16*c^2*v^2*U/a^8) (2*upperExponent T ε+12*ε)
      (div_nonneg (by positivity) (pow_nonneg ha.le _)) hMpool hδpool
    have heq : (n^(upperExponent T ε))^2*n^(7+12*ε)=
        n^(2*upperExponent T ε+12*ε)*n^7 := by
      rw [←Real.rpow_natCast (n^(upperExponent T ε)),←Real.rpow_mul hn0.le,
        ←Real.rpow_add hn0,←Real.rpow_natCast (n),←Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    calc
      _ = ((2:ℝ)^j*a^4)^2*S := by ring
      _ ≤ (4*c*factor P n ε T)^2*(E4 P:ℝ) := hpool
      _ ≤ (4*c*(v*n^(upperExponent T ε)))^2*(U*n^(7+12*ε)) := by gcongr
      _ = 16*c^2*v^2*U*((n^(upperExponent T ε))^2*n^(7+12*ε)) := by ring
      _ = a^8*((16*c^2*v^2*U/a^8)*n^(2*upperExponent T ε+12*ε))*n^7 := by
        rw [heq]
        field_simp [ne_of_gt ha] <;> ring
      _ ≤ a^8*Z*n^7 := by gcongr
      _ = _ := by ring
  have hJZ : (bucketCount P:ℝ)≤Z :=
    (bin_bound P hn he hp hP).trans (comp A ε hA.le hMA hδε)
  have h8Z : (E8 P:ℝ)≤Z*n^15 := by
    have hcoef := comp C (30*ε) hC hMC hδ8
    calc
      _ ≤ C*n^(15+30*ε) := h8
      _ = (C*n^(30*ε))*n^15 := by
        rw [show (15+30*ε)=(30*ε+15) by ring,Real.rpow_add hn0]
        norm_num
        ring
      _ ≤ _ := by gcongr
  exact ⟨hZ1,hPlo.trans (mul_le_mul_of_nonneg_right hZ5 (by positivity)),hsizeZ,hmassZ,hpoolZ,hJZ,h8Z⟩

/-- A fixed finite horizon can be chosen large enough that the
dimension power loss leaves room to discard the diagonal. -/
theorem loss_exponent_gate {T : ℕ} {ε : ℝ}
    (hT : 128≤T) (he : 0<ε)
    (hsmall : ε*(324+18*(charge T:ℝ))≤1/4) :
    2*lossExponent T ε+3*ε≤1/2 := by
  have ht : (128:ℝ)≤T := by exact_mod_cast hT
  have ht0 : 0<(T:ℝ) := by linarith
  have hh := mul_le_mul_of_nonneg_right ht (by positivity : 0≤(3+3*ε)/128)
  have hdiv : (3+3*ε)/(T:ℝ)≤(3+3*ε)/128 :=
    (div_le_iff₀ ht0).mpr (by nlinarith only [hh])
  unfold lossExponent upperExponent
  nlinarith only [hdiv,hsmall,he.le]

def heightThreshold (T : ℕ) (ε C U : ℝ) : ℝ :=
  max 1 ((64*(lossConstant T ε C U)^2)^2)

/-- The explicit dimension threshold supplies the large-graph margin,
with the actual original upper height r≤16 n^(3+3ε). -/
theorem eventual_size_margin {T : ℕ} {n ε C U r s : ℝ}
    (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hExp : 2*lossExponent T ε+3*ε≤1/2)
    (hN : heightThreshold T ε C U≤n)
    (hr : 0≤r) (hs : 0≤s)
    (hrup : r≤16*n^(3+3*ε))
    (hsize : n^4≤lossZ T n ε C U*r*s) :
    4*lossZ T n ε C U≤s := by
  let M := lossConstant T ε C U
  let Z := lossZ T n ε C U
  let δ := lossExponent T ε
  have hn0 : 0<n := by linarith
  have hA := binConstant_pos he
  have ha := retained_pos (ε:=ε) (C:=C) (T:=T) he
  have hM : 0<M := by unfold M lossConstant coefficient; positivity
  have hZ : 0<Z := by unfold Z lossZ; positivity
  have hN' : (64*M^2)^2≤n := (le_max_right _ _).trans hN
  have hroot := Real.rpow_le_rpow (by positivity : 0≤(64*M^2)^2) hN'
    (by norm_num : 0≤(1/2:ℝ))
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤64*M^2)] at hroot
  norm_num at hroot
  have hpower : 64*Z^2*n^(3+3*ε)≤n^4 := by
    have heq : (n^δ)^2*n^(3+3*ε)=n^(2*δ+3+3*ε) := by
      rw [←Real.rpow_natCast (n^δ),←Real.rpow_mul hn0.le,←Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    calc
      _ = (64*M^2)*((n^δ)^2*n^(3+3*ε)) := by unfold Z lossZ M δ; ring
      _ = (64*M^2)*n^(2*δ+3+3*ε) := by rw [heq]
      _ ≤ n^(1/2:ℝ)*n^(2*δ+3+3*ε) := by gcongr
      _ = n^(1/2+2*δ+3+3*ε) := by rw [←Real.rpow_add hn0]; congr 1; ring
      _ ≤ n^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by dsimp [δ] at *; linarith)
      _ = _ := by norm_num
  apply le_of_mul_le_mul_left _ (by positivity : 0<16*Z*n^(3+3*ε))
  calc
    _ = 64*Z^2*n^(3+3*ε) := by ring
    _ ≤ n^4 := hpower
    _ ≤ Z*r*s := hsize
    _ ≤ Z*(16*n^(3+3*ε))*s := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Apply the source envelopes to the same chosen height and class,
then split the full selected overlap mass back into its original
disjoint blocks. -/
theorem source_height_and_split {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (hT : 128≤T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hPlo : n^3≤5*(P.card:ℝ))
    (hsmall : ε*(324+18*(charge T:ℝ))≤1/4)
    (hN : diagonalThreshold T ε C U≤n)
    (hNheight : heightThreshold T ε C U≤n)
    (h4 : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
    {us : List (TrimmedPiece P T n ε C U)} {R : Finset G}
    (trace : TrimTrace P T n ε C U P us R) :
    ∃ j∈range (bucketCount P), ∃ l∈range (bucketCount P), ∃ k∈range (bucketCount P),
      let ws := trimHeightGroup us j
      let W := trimEdgeUnion ws
      let F := selectedEdges W l
      let H := offEdges F
      let bs := ws.map fun u => u.vertices
      let s := targetSize n ε C T j
      let Z := lossZ T n ε C U
      2*P.card≤H.card ∧
      ws.length*s≤P.card ∧
      (2:ℝ)^j≤2*Z^4*(2:ℝ)^l ∧
      (2:ℝ)^j≤4096*Z^27*(2:ℝ)^k ∧
      (2:ℝ)^l≤2048*Z^23*(2:ℝ)^k ∧
      offMass P H≤bucketCount P*2^(k+1)*(overlapClass P H k).card ∧
      (∑ p∈overlapClass P H k,count P H p)=
        (bs.map fun B => blockMass P H (overlapClass P H k) B).sum ∧
      H.card^2≤2*P.card*offMass P H ∧
      1≤Z ∧ (P.card:ℝ)*s≤2*Z*(H.card:ℝ) ∧ (bucketCount P:ℝ)≤Z ∧ n^4≤Z*(2:ℝ)^j*s ∧
      ((2:ℝ)^j)^2*((edgeBand W l).card:ℝ)≤Z*n^7 := by
  have hch : 0≤(charge T:ℝ) := by positivity
  have hsmall' : ε*(5*(charge T:ℝ)+66)≤1/2 := by nlinarith
  obtain ⟨j,hj,l,hl,k,hk,hbig,hnonzero,hcover,hfloor,hsize,hUpper,hbudget,
    hbpair,hHP,hHbs,hcap,hrow,hm,hcomity,hpop⟩ :=
      source_local_comity (by omega : 24≤T) hn he hC hU hp hP hsmall' hN trace
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let F := selectedEdges W l
  let H := offEdges F
  let bs := ws.map fun u => u.vertices
  let s := targetSize n ε C T j
  let Z := lossZ T n ε C U
  have henv := loss_envelopes P (by omega : 0<T) hn he hC hU hp hP hPlo
    (by positivity : 0≤(s:ℝ)) (by positivity : 0≤(F.card:ℝ))
    (by positivity : 0≤((edgeBand W l).card:ℝ)) hsize hfloor.le hbudget h4 h8
  obtain ⟨hZ,hpZ,hsZ,hFZ,hpoolZ,hJZ,h8Z⟩ := henv
  have hj' : j≤Nat.log 2 P.card := by
    have h := mem_range.mp hj
    unfold bucketCount at h
    omega
  have hrnat : (2:ℕ)^j≤P.card :=
    (Nat.pow_le_pow_right (by decide) hj').trans (Nat.pow_log_le_self 2 (Nat.ne_of_gt hp))
  have hrup : (2:ℝ)^j≤16*n^(3+3*ε) :=
    (show (2:ℝ)^j≤P.card by exact_mod_cast hrnat).trans hP
  have hsmargin := eventual_size_margin hn he hC hU (loss_exponent_gate hT he hsmall)
    hNheight (by positivity : 0≤(2:ℝ)^j) (by positivity : 0≤(s:ℝ)) hrup hsZ
  have hspos : 0<(s:ℝ) := by linarith
  have hhalfR : (F.card:ℝ)≤2*(H.card:ℝ) := by exact_mod_cast hnonzero
  have hlargeR := large_graph_gate (by linarith : 0<Z) (by positivity : 0≤(P.card:ℝ))
    hsmargin hFZ hhalfR
  have hlarge : 2*P.card≤H.card := by exact_mod_cast hlargeR
  have hbs : ∀ B∈bs,B.card=s := by
    intro B hB
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hB
    have heq : u.parent.height=j := by simpa using (List.mem_filter.mp hu).2
    simpa only [heq] using u.size_eq
  have hbsP : ∀ B∈bs,B⊆P := by
    intro B hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    exact u.vertices_source.trans u.parent.source_sub
  have hKp : ws.length*s≤P.card := by
    simpa [bs] using vertex_budget P bs hbpair hbsP s hbs
  have hKpR : (ws.length:ℝ)*(s:ℝ)≤P.card := by exact_mod_cast hKp
  have hbandR : (F.card:ℝ)≤2*(2:ℝ)^l*((edgeBand W l).card:ℝ) := by
    have hh : (F.card:ℝ)≤(2:ℝ)^(l+1)*((edgeBand W l).card:ℝ) := by exact_mod_cast hUpper
    simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hh
  have ht := difference_height (by linarith : 0<n) hZ
    (by positivity : 0≤(P.card:ℝ)) (by positivity : 0≤(s:ℝ)) (by positivity : 0≤(2:ℝ)^j)
    (by positivity : 0≤(F.card:ℝ)) (by positivity : 0≤((edgeBand W l).card:ℝ))
    (by positivity : 0≤(2:ℝ)^l) hpZ hsZ hFZ hpoolZ hbandR
  have hoff := off_mass_floor P H hHP hlarge
  have henergy : (2^l)^4*H.card^4≤
      16*(bucketCount P)^2*2^k*P.card^2*(ws.length*s^2)*E8 P := by
    calc
      _ = (2^l)^4*(H.card^2)^2 := by ring
      _ ≤ (2^l)^4*(2*P.card*offMass P H)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hoff 2)
      _ = (4*P.card^2)*((2^l)^4*(offMass P H)^2) := by ring
      _ ≤ (4*P.card^2)*(4*(bucketCount P)^2*2^k*(ws.length*s^2)*E8 P) :=
        Nat.mul_le_mul_left _ hcomity
      _ = _ := by ring
  have henergyR : ((2:ℝ)^l)^4*(H.card:ℝ)^4≤
      16*(bucketCount P:ℝ)^2*(2:ℝ)^k*(P.card:ℝ)^2*((ws.length:ℝ)*(s:ℝ)^2)*(E8 P:ℝ) := by
    exact_mod_cast henergy
  have hq := overlap_height (by linarith : 0<n) hZ (by exact_mod_cast hp : 0<(P.card:ℝ))
    hspos (by positivity : 0≤(2:ℝ)^j) (by positivity : 0≤(H.card:ℝ))
    (by positivity : 0≤(ws.length:ℝ)) (by positivity : 0≤(bucketCount P:ℝ))
    (by positivity : 0≤(2:ℝ)^l) (by positivity : 0≤(2:ℝ)^k)
    (by positivity : 0≤(E8 P:ℝ)) hpZ hsZ hFZ hhalfR hKpR hJZ h8Z ht henergyR
  have hFfloor : (P.card:ℝ)*s≤2*Z*(H.card:ℝ) := by
    calc
      _ ≤ Z*(F.card:ℝ) := hFZ
      _ ≤ Z*(2*(H.card:ℝ)) := mul_le_mul_of_nonneg_left hhalfR (by linarith)
      _ = _ := by ring
  exact ⟨j,hj,l,hl,k,hk,hlarge,hKp,ht,hq.1,hq.2,hm,
    mass_split P H _ bs hbpair hHbs,hoff,hZ,hFfloor,hJZ,hsZ,hpoolZ⟩

#print axioms vertex_budget
#print axioms common_split
#print axioms mass_split
#print axioms difference_height
#print axioms overlap_height
#print axioms large_graph_gate
#print axioms loss_envelopes
#print axioms loss_exponent_gate
#print axioms eventual_size_margin
#print axioms source_height_and_split
end SpectrumComityScale
