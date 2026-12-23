import SpectrumSecondDensity

/-! Assemble the covers of the actual surviving blocks, then choose
one of their original offset sets and recover disjoint translated
pieces in its span. The common universe only bounds the offset set. -/
noncomputable section
open scoped Classical BigOperators Pointwise
open Finset Module MixedEnergyGraph SpectrumSecondDensity SpectrumUniverseScale
open SpectrumWideSecondLevel SpectrumCommonSecondLevel
namespace SpectrumAssembleBlocks
set_option maxHeartbeats 1500000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def offsetLoss (M C X : ℝ) (m : ℕ) : ℝ :=
  densityConstant M m*X^146*(16*(2*(densityBudget M C X m:ℝ))^3)

def coverFactor (M C X : ℝ) (m : ℕ) : ℕ := 4*densityBudget M C X m

def differenceFactor (M C n θ η : ℝ) (m m2 : ℕ) : ℕ :=
  131072*(2*(2*densityBudget M C (n^θ) m)^2)^6*(relativeBudget M C n θ η m m2)^4

/-- Reuse the actual varying-threshold extraction, not a new
extraction at the smaller common threshold. -/
theorem family_from_extraction (J : Finset (Finset G)) (P D : Finset G)
    (uB : Finset G → ℕ) {s L u m m2 : ℕ} {M C n θ η : ℝ}
    (hdis : (J : Set (Finset G)).PairwiseDisjoint id)
    (hBP : ∀ B∈J,B⊆P) (hs : ∀ B∈J,B.card=s)
    (hK2 : ∀ B∈J,SecondLevelBlockTransfer.second D
      (popular B (threshold B (64*L))) (uB B)⊆popular D u)
    (hE : ∀ B∈J,extractionWitness B D s L (uB B) M C n θ η m m2)
    (hM : 1≤M) (hn : 1≤n) :
    ∃ covers : CommonBlockHandoff.Covers J P D u
      (coverFactor M C (n^θ) m) (differenceFactor M C n θ η m m2),
      covers.block=id ∧
      (∀ B∈J,covers.offset B⊆SecondLevelBlockTransfer.second D
        (popular B (threshold B (64*L))) (uB B)) ∧
      (∀ B∈J,n≤offsetLoss M C (n^θ) m*((covers.offset B).card:ℝ)) := by
  classical
  let L2 := densityBudget M C (n^θ) m
  let R2 := relativeBudget M C n θ η m m2
  have hM0 : 0≤M := by linarith
  have hdata : ∀ B : Finset G,∃ T X Z : Finset G,B∈J →
      T⊆SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B) ∧
      T.Nonempty ∧ X⊆B ∧ Z⊆B ∧ (T-T).card≤differenceFactor M C n θ η m m2*T.card ∧
      Z⊆X.biUnion (fun x=>SpectrumPieceExtraction.shift x T) ∧
      B.card≤coverFactor M C (n^θ) m*Z.card ∧
      X.card*T.card≤coverFactor M C (n^θ) m*B.card ∧
      n≤offsetLoss M C (n^θ) m*(T.card:ℝ) := by
    intro B
    by_cases hB : B∈J
    · obtain ⟨hKne,hq,hInc,hrel,T,hT,X,hX,Z,hZ,hpop,hTsize,hdiff,hcover,hmass,hcenters,hpopB⟩ := hE B hB
      have hTne : T.Nonempty := by
        apply card_pos.mp
        by_contra! hz
        have hz' : T.card=0 := by omega
        rw [hz',mul_zero] at hTsize
        exact (not_le_of_gt (card_pos.mpr hKne)) hTsize
      have hsmall : (T-T).card≤differenceFactor M C n θ η m m2*T.card := by
        rw [←PopularPoolRankBound.differences_eq_sub]
        exact hdiff
      have hTc : (((SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)).card):ℝ)≤
          16*(2*(L2:ℝ))^3*(T.card:ℝ) := by exact_mod_cast hTsize
      have hfloor : n≤offsetLoss M C (n^θ) m*(T.card:ℝ) := calc
        _ ≤ _ := hq
        _ ≤ densityConstant M m*(n^θ)^146*(16*(2*(L2:ℝ))^3*(T.card:ℝ)) := by
          apply mul_le_mul_of_nonneg_left hTc
          unfold densityConstant
          positivity
        _ = _ := by unfold offsetLoss L2; ring
      exact ⟨T,X,Z,fun _=>⟨hT,hTne,hX,hZ,hsmall,hcover,by rw [hs B hB]; exact hmass,
        by rw [hs B hB]; exact hcenters,hfloor⟩⟩
    · exact ⟨∅,∅,∅,fun hh=>(hB hh).elim⟩
  choose T X Z h using hdata
  let cov : CommonBlockHandoff.Covers J P D u
      (coverFactor M C (n^θ) m) (differenceFactor M C n θ η m m2) :=
    ⟨id,X,T,Z,hdis,hBP, (fun B hB=>(h B hB).2.2.1),
      (fun B hB=>(h B hB).2.1), (fun B hB=>(h B hB).1.trans (hK2 B hB)),
      (fun B hB=>(h B hB).2.2.2.1), (fun B hB=>(h B hB).2.2.2.2.2.1),
      (fun B hB=>(h B hB).2.2.2.2.2.2.1),
      (fun B hB=>(h B hB).2.2.2.2.2.2.2.1),
      (fun B hB=>(h B hB).2.2.2.2.1)⟩
  exact ⟨cov,rfl,fun B hB=>(h B hB).1,fun B hB=>(h B hB).2.2.2.2.2.2.2.2⟩

/-- The heavy surviving blocks still carry a cubic source mass up to
the exact original global/local pair-loss factors. -/
theorem heavy_mass_scale {p i j s n Z bins : ℝ}
    (hn : 0≤n) (hs : 0≤s) (hj0 : 0≤j) (hZ : 0≤Z) (hbin : 0≤bins)
    (hp : n^3≤5*p)
    (hi : p≤64*Z^2*bins^2*i*s)
    (hj : i≤1024*Z^2*bins^2*j)
    (hbins : bins≤Z) :
    n^3≤327680*Z^8*(j*s) := by
  calc
    _ ≤5*p := hp
    _ ≤5*(64*Z^2*bins^2*i*s) := by gcongr
    _ ≤5*(64*Z^2*bins^2*(1024*Z^2*bins^2*j)*s) := by gcongr
    _ =327680*Z^4*bins^4*(j*s) := by ring
    _ ≤ _ := by
      have h1 := pow_le_pow_left₀ hbin hbins 4
      calc
        _ ≤327680*Z^4*Z^4*(j*s) := by gcongr
        _ = _ := by ring

def blockLoss (M X : ℝ) : ℝ := 327680*M^8*X^8
def centerLoss (M C X : ℝ) (m : ℕ) : ℝ :=
  offsetLoss M C X m*(coverFactor M C X m:ℝ)*16*X^3
def universeLoss (M C X : ℝ) (m : ℕ) : ℝ := universeConstant M C m*X^836
def coveredLoss (M C X : ℝ) (m : ℕ) : ℝ :=
  blockLoss M X*(coverFactor M C X m:ℝ)
def commonLoss (M C X : ℝ) (m : ℕ) : ℝ :=
  4*(coveredLoss M C X m)^2*universeLoss M C X m*centerLoss M C X m
def pieceLoss (M C X : ℝ) (m : ℕ) : ℕ :=
  ⌈max 1 (max (commonLoss M C X m) (max (4*centerLoss M C X m) (2*universeLoss M C X m)))⌉₊

section Assemble
variable {F : Type*} [Field F] [Module F G] [Module.Finite F G]

def assemblyWitness (J : Finset (Finset G)) (P D : Finset G)
    (M C n θ η : ℝ) (m m2 u : ℕ)
    (cov : CommonBlockHandoff.Covers J P D u
      (coverFactor M C (n^θ) m) (differenceFactor M C n θ η m m2)) : Prop :=
    ∃ j∈J,∃ V : Submodule F G,∃ labels : Finset G,
      ∃ offsets : G → Finset G,∃ Z rest : Finset G,
      let N := ⌊n⌋₊
      let B0 := pieceLoss M C (n^θ) m
      labels⊆J.biUnion cov.center ∧ Z⊆J.biUnion cov.covered ∧
      n^3≤commonLoss M C (n^θ) m*(Z.card:ℝ) ∧
      finrank F V < (2*(differenceFactor M C n θ η m m2+1)+1)*
        (Nat.log 2 (popular D u).card+1) ∧
      N^2≤2*B0^2*labels.card ∧
      (∀ a∈labels,N≤2*B0^2*(offsets a).card ∧
        offsets a⊆cov.offset j ∧ (∀ x∈offsets a,x∈V) ∧
        offsets a⊆popular D u ∧ SpectrumPieceExtraction.shift a (offsets a)⊆P) ∧
      (∀ a∈labels,∀ b∈labels,a≠b →
        Disjoint (SpectrumPieceExtraction.shift a (offsets a)) (SpectrumPieceExtraction.shift b (offsets b))) ∧
      (∀ a∈labels,Disjoint rest (SpectrumPieceExtraction.shift a (offsets a))) ∧
      rest ∪ labels.biUnion (fun a=>SpectrumPieceExtraction.shift a (offsets a))=Z

/-- Use the actual common pool bound rather than reintroducing a
hypothetical numerical first/second threshold. -/
theorem assemble_actual (J : Finset (Finset G)) (P D : Finset G)
    {s u m m2 : ℕ} {M C n θ η : ℝ}
    (cov : CommonBlockHandoff.Covers J P D u
      (coverFactor M C (n^θ) m) (differenceFactor M C n θ η m m2))
    (hblock : cov.block=id) (hJ : J.Nonempty)
    (hs : ∀ B∈J,B.card=s) (hsp : 0<s)
    (hn : 2≤n) (hθ : 0≤θ) (he : 0≤C) (hM : 1≤M)
    (hMass : n^3≤blockLoss M (n^θ)*((J.card:ℝ)*s))
    (hP : (P.card:ℝ)≤16*n^3*(n^θ)^3)
    (hPool : ((popular D u).card:ℝ)≤universeLoss M C (n^θ) m*n)
    (hOffset : ∀ B∈J,n≤offsetLoss M C (n^θ) m*((cov.offset B).card:ℝ)) :
    assemblyWitness (F:=F) J P D M C n θ η m m2 u cov := by
  let pool := popular D u
  let Y := J.biUnion cov.covered
  let X := J.biUnion cov.center
  let x := n^θ
  let P0 := coverFactor M C x m
  let k := differenceFactor M C n θ η m m2+1
  let A := coveredLoss M C x m
  let B := universeLoss M C x m
  let U0 := centerLoss M C x m
  let W := commonLoss M C x m
  let Q := offsetLoss M C x m
  have hnp : 0<n := by linarith
  have hM0 : 0≤M := by linarith
  have hx : 1≤x := Real.one_le_rpow (by linarith) hθ
  have hx0 : 0≤x := by linarith
  have hQ : 0≤Q := by unfold Q offsetLoss densityConstant; positivity
  have hA : 0≤A := by unfold A coveredLoss blockLoss; positivity
  have hB : 0≤B := by unfold B universeLoss universeConstant; positivity
  have hU0 : 0≤U0 := by unfold U0 centerLoss; positivity
  have hW : 0≤W := by unfold W commonLoss; positivity
  have hblocks : (J.biUnion cov.block).card=J.card*s := by
    rw [card_biUnion cov.disjoint]
    simp only [hblock,id_eq]
    calc
      _ = ∑ _B∈J,s := sum_congr rfl fun B hB=>hs B hB
      _ = _ := by simp
  have hblockSub : J.biUnion cov.block⊆P := by
    intro a ha
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
    exact cov.inSpectrum j hj ha
  have hjMass : (J.card:ℝ)*s≤(P.card:ℝ) := by
    have h := card_le_card hblockSub
    rw [hblocks] at h
    exact_mod_cast h
  have hYm : n^3≤A*(Y.card:ℝ) := by
    have hcov := cov.union_mass
    rw [hblocks] at hcov
    have hcov' : (J.card:ℝ)*s≤(P0:ℝ)*(Y.card:ℝ) := by exact_mod_cast hcov
    calc
      _ ≤ blockLoss M x*((J.card:ℝ)*s) := hMass
      _ ≤ blockLoss M x*((P0:ℝ)*(Y.card:ℝ)) := by
        apply mul_le_mul_of_nonneg_left hcov'
        unfold blockLoss; positivity
      _ = _ := by unfold A coveredLoss P0; ring
  obtain ⟨j0,hj0,hmax⟩ := exists_max_image J (fun B=>(cov.center B).card) hJ
  let U := (cov.center j0).card
  have hU : 0<U := by
    by_contra! hz
    have hz' : (cov.center j0).card=0 := by omega
    have hcenter : cov.center j0=∅ := card_eq_zero.mp hz'
    have hc := cov.cover j0 hj0
    have hcz : cov.covered j0=∅ := by
      apply subset_empty.mp
      intro a ha
      have hh := hc ha
      simpa [hcenter] using hh
    have hm := cov.mass j0 hj0
    rw [hcz,card_empty,mul_zero,hblock] at hm
    change j0.card≤0 at hm
    rw [hs j0 hj0] at hm
    omega
  have hcenter0 : n*(U:ℝ)≤Q*(P0:ℝ)*s := by
    have hcb := cov.center_budget j0 hj0
    rw [hblock] at hcb
    change (cov.center j0).card*(cov.offset j0).card≤P0*j0.card at hcb
    rw [hs j0 hj0] at hcb
    have hcb' : (U:ℝ)*((cov.offset j0).card:ℝ)≤(P0:ℝ)*s := by exact_mod_cast hcb
    calc
      _ ≤ (Q*((cov.offset j0).card:ℝ))*(U:ℝ) := mul_le_mul_of_nonneg_right (hOffset j0 hj0) (by positivity)
      _ = Q*((U:ℝ)*((cov.offset j0).card:ℝ)) := by ring
      _ ≤ Q*((P0:ℝ)*s) := mul_le_mul_of_nonneg_left hcb' hQ
      _ = _ := by ring
  have hUJ : (U:ℝ)*J.card≤U0*n^2 := by
    apply le_of_mul_le_mul_left _ hnp
    calc
      _ = (n*(U:ℝ))*(J.card:ℝ) := by ring
      _ ≤ (Q*(P0:ℝ)*s)*(J.card:ℝ) := mul_le_mul_of_nonneg_right hcenter0 (by positivity)
      _ = Q*(P0:ℝ)*((J.card:ℝ)*s) := by ring
      _ ≤ Q*(P0:ℝ)*(P.card:ℝ) := by gcongr
      _ ≤ Q*(P0:ℝ)*(16*n^3*x^3) := by gcongr
      _ = _ := by unfold U0 centerLoss Q P0; ring
  have hXcard : (X.card:ℝ)≤U0*n^2 := by
    have h := card_biUnion_le_card_mul J cov.center U hmax
    have h' : (X.card:ℝ)≤(J.card:ℝ)*U := by exact_mod_cast h
    exact h'.trans (by simpa [mul_comm] using hUJ)
  have hpool : pool.Nonempty := (cov.offset_nonempty j0 hj0).mono (cov.offset_in j0 hj0)
  obtain ⟨j,hj,Z,hZ,V,hV,hRank,hcover,hMassZ⟩ :=
    SmallDifferenceSpan.common_cover_small_span (F:=F) J Y pool cov.offset cov.center
      hJ hU hpool (Nat.succ_pos _) cov.offset_in hmax cov.offset_nonempty
      (fun B hB=>card_le_card (cov.offset_in B hB))
      (fun B hB=>(cov.small B hB).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) cov.union_cover
  have hmZ : (Y.card:ℝ)^2≤4*(pool.card:ℝ)*(U:ℝ)*(J.card:ℝ)*(Z.card:ℝ) := by exact_mod_cast hMassZ
  have hZmass : n^3≤W*(Z.card:ℝ) := by
    apply le_of_mul_le_mul_left _ (pow_pos hnp 3)
    calc
      _ = (n^3)^2 := by ring
      _ ≤ (A*(Y.card:ℝ))^2 := pow_le_pow_left₀ (by positivity) hYm _
      _ = A^2*(Y.card:ℝ)^2 := by ring
      _ ≤ A^2*(4*(pool.card:ℝ)*(U:ℝ)*(J.card:ℝ)*(Z.card:ℝ)) := by gcongr
      _ = 4*A^2*(pool.card:ℝ)*((U:ℝ)*J.card)*(Z.card:ℝ) := by ring
      _ ≤ 4*A^2*(B*n)*(U0*n^2)*(Z.card:ℝ) := by gcongr
      _ = _ := by unfold W commonLoss A B U0; ring
  let N := ⌊n⌋₊
  let B0 := pieceLoss M C x m
  have hN2 : 2≤N := Nat.le_floor (by exact_mod_cast hn)
  have hN : 0<N := by omega
  have hNle : (N:ℝ)≤n := Nat.floor_le (by linarith)
  have hNhi : n≤2*(N:ℝ) := by
    have hh := Nat.lt_floor_add_one n
    have hN' : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
    change n<(N:ℝ)+1 at hh
    linarith
  have hB0 : 0<B0 := by
    have h := Nat.le_ceil (max 1 (max W (max (4*U0) (2*B))))
    have h1 : (1:ℝ)≤max 1 (max W (max (4*U0) (2*B))) := le_max_left _ _
    have h' : (1:ℝ)≤B0 := h1.trans h
    exact_mod_cast h'
  have hZceil : W≤(B0:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_ceil _))
  have hXceil : 4*U0≤(B0:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_ceil _)))
  have hTceil : 2*B≤(B0:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_ceil _)))
  have hZint : N^3≤B0*Z.card := by
    have hh : (N:ℝ)^3≤(B0:ℝ)*(Z.card:ℝ) := calc
      _ ≤ n^3 := pow_le_pow_left₀ (by positivity) hNle _
      _ ≤ W*(Z.card:ℝ) := hZmass
      _ ≤ _ := mul_le_mul_of_nonneg_right hZceil (by positivity)
    exact_mod_cast hh
  have hXint : X.card≤B0*N^2 := by
    have hh : (X.card:ℝ)≤(B0:ℝ)*(N:ℝ)^2 := calc
      _ ≤ U0*n^2 := hXcard
      _ ≤ U0*(2*(N:ℝ))^2 := by gcongr
      _ = (4*U0)*(N:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hXceil (by positivity)
    exact_mod_cast hh
  have hTint : (cov.offset j).card≤B0*N := by
    have hh : ((cov.offset j).card:ℝ)≤(B0:ℝ)*(N:ℝ) := calc
      _ ≤ (pool.card:ℝ) := by exact_mod_cast card_le_card (cov.offset_in j hj)
      _ ≤ B*n := hPool
      _ ≤ B*(2*(N:ℝ)) := by gcongr
      _ = (2*B)*(N:ℝ) := by ring
      _ ≤ _ := by gcongr
    exact_mod_cast hh
  obtain ⟨labels,hlabels,O,rest,hcount,hpieces,hdis,hrest,hpartition⟩ :=
    SpectrumCoverBudget.extract_at_source_scale X (cov.offset j) Z P
      (cov.offset j : Set G) hN hB0 (hZ.trans cov.union_in) (fun _ hx=>hx) hcover hZint hXint hTint
  refine ⟨j,hj,V,labels,O,Z,rest,hlabels,hZ,hZmass,hRank,?_,?_,hdis,hrest,hpartition⟩
  · simpa [pow_two,mul_assoc] using hcount
  · intro a ha
    obtain ⟨hsize,hmem,hsub⟩ := hpieces a ha
    exact ⟨by simpa [pow_two,mul_assoc] using hsize,hmem,fun x hx=>hV x (hmem x hx),
      fun x hx=>cov.offset_in j hj (hmem x hx),hsub⟩

end Assemble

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

open SpectrumAllAnchors SpectrumCommonSecondLevel
section Source
variable {G 𝔽 : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field 𝔽] [Module 𝔽 G] [Module.Finite 𝔽 G]

theorem source_assembled_span {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
          (∀ B∈J,u≤uB B ∧
            SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)⊆popular D u ∧
            wholeSelected P B D H S s (bucketCount P) R b L Z (uB B) ∧
            extractionWitness B D s L (uB B) M C n θ η steps m2) ∧
          ∃ cov : CommonBlockHandoff.Covers J P D u
            (coverFactor M C (n^θ) steps) (differenceFactor M C n θ η steps m2),
            cov.block=id ∧
            (∀ B∈J,cov.offset B⊆SecondLevelBlockTransfer.second D
              (popular B (threshold B (64*L))) (uB B)) ∧
            (∀ B∈J,n≤offsetLoss M C (n^θ) steps*((cov.offset B).card:ℝ)) ∧
            assemblyWitness (F:=𝔽) J P D M C n θ η steps m2 u cov) ∧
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
    source_second_extraction (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNnew hη hηmax heη hm2 hmη hδ2 hNaux hNspan hsparse trace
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
  let X := n^θ
  let δ := lossExponent T ε
  have hM : 1≤M := source_constant_ge_one (T:=T) he hC hU
  have hδθ' : δ≤θ := by
    have htwo : 1≤(2:ℝ)^steps := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_left htwo hδ
    have hh' : δ≤100*δ*(2:ℝ)^steps := by nlinarith only [hh,hδ]
    exact hh'.trans hδθ
  have hZeq : Z=M*n^δ := rfl
  have hZX : Z≤M*X := by rw [hZeq]; exact (z_envelope hn hM hδ hδθ').2
  obtain ⟨hI,hD,hDV,ht,hocc,hMass,hfloor⟩ := hcommon
  have hdata : ∀ B∈vs,B⊆P ∧ B.card=s ∧ B.Nonempty := by
    intro B hB
    obtain ⟨d,a,Y,w,T',K',X',D',hAB,hBP,hs,ha,_⟩ := hlocal B hB
    exact ⟨hBP,hs,⟨a,hAB ha⟩⟩
  have hIcard : I.card=vs.length := distinct_blocks vs hpair (fun B hB=>(hdata B hB).2.2)
  obtain ⟨B0,hB0⟩ := hI
  have hs : 0<s := by
    obtain ⟨_,hh,hne⟩ := hdata B0 (List.mem_toFinset.mp hB0)
    rw [←hh]; exact card_pos.mpr hne
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have hp' : 0<(P.card:ℝ) := by exact_mod_cast hp
  have hcount' : (H.card:ℝ)^2≤16*(bucketCount P:ℝ)^2*(P.card:ℝ)*(I.card:ℝ)*(s:ℝ)^3 := by
    rw [hIcard]; exact_mod_cast hcount
  have hi := block_count hp' hs' (by positivity) hFfloor hcount'
  obtain ⟨hJ,hJI,hJM,hJcount,hwide,hcommon2,hfirst,hOld⟩ := hheavy
  refine ⟨hJ,hJI,hJM,hJcount,hwide,?_,hfirst,hOld⟩
  obtain ⟨u,hu,hUniverse,hscale,hthreshold,hE8,uB,huB,hallB⟩ := hcommon2
  refine ⟨u,hu,hUniverse,hscale,hthreshold,hE8,uB,huB,?_,?_⟩
  · exact hallB
  have hd : (J : Set (Finset G)).PairwiseDisjoint id :=
    fun B hB C hC hne=>list_disjoint vs hpair (hJI hB) (hJI hC) hne
  have hBP : ∀ B∈J,B⊆P := fun B hB=>(hdata B (List.mem_toFinset.mp (hJI hB))).1
  have hsJ : ∀ B∈J,B.card=s := fun B hB=>(hdata B (List.mem_toFinset.mp (hJI hB))).2.1
  obtain ⟨cov,hblock,hoffset,hOffset⟩ :=
    family_from_extraction J P D uB hd hBP hsJ (fun B hB=>(hallB B hB).2.1)
      (fun B hB=>(hallB B hB).2.2.2) hM hn
  have hm := heavy_mass_scale (by linarith : 0≤n) hs'.le
    (by positivity : 0≤(J.card:ℝ)) (by linarith : 0≤Z) (by positivity : 0≤(bucketCount P:ℝ))
    hPlo hi hJcount hJZ
  have hMassJ : n^3≤blockLoss M X*((J.card:ℝ)*s) := calc
    _ ≤327680*Z^8*((J.card:ℝ)*s) := hm
    _ ≤327680*(M*X)^8*((J.card:ℝ)*s) := by gcongr
    _ = _ := by unfold blockLoss; ring
  have hn' : 0<n := by linarith
  have hP' : (P.card:ℝ)≤16*n^3*X^3 := calc
    _ ≤16*n^(3+3*ε) := hP
    _ =16*n^3*n^(3*ε) := by rw [Real.rpow_add hn']; norm_num; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold X
      rw [←Real.rpow_natCast,←Real.rpow_mul hn'.le]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)
  have hn2 : 2≤n := by have hh := (le_max_left 256 ((budgetConstant (2*M) θ steps)^(1/θ))).trans hNnew; linarith
  have hUniverse' : ((popular D u).card:ℝ)≤universeLoss M C X steps*n := calc
    _ ≤ C*(firstConstant M)^4*(secondConstant M steps)^2*n*X^836 := hUniverse
    _ = _ := by unfold universeLoss universeConstant; ring
  exact ⟨cov,hblock,hoffset,hOffset,
    assemble_actual (F:=𝔽) J P D cov hblock hJ hsJ hs hn2 hθ.le hC hM hMassJ hP' hUniverse' hOffset⟩

#print axioms source_assembled_span
end Source

#print axioms family_from_extraction
#print axioms heavy_mass_scale
#print axioms assemble_actual
end SpectrumAssembleBlocks
