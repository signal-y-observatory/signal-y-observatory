import SpectrumCommonDisplacements

/-! Retain the same terminal overlap class throughout the quantitative
block extraction. The size and density estimates refer to actual
vertices and edges of the original source, not merely to a second
existential terminal class. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDenseBlock SpectrumDisjointBlocks
namespace SpectrumBlockScale
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem dense_block_at (P : Finset G) {j k : ℕ}
    (hpos : 0<offDiagonal P j)
    (hm : offDiagonal P j≤bucketCount P*2^(k+1)*(overlapBand P j k).card) :
    ∃ x∈band P j, ∃ a∈anchors P x, ∃ W H,
      W=block (a:G) (atAnchor P (row P j k x) a) ∧
      H=blockEdges (a:G) (denseOffsets P (anchors P x) (atAnchor P (row P j k x) a) (2^k)) ∧
      W⊆P ∧ H⊆W ×ˢ W ∧ W.Nonempty ∧ H.Nonempty ∧
      (2^j)*offDiagonal P j≤4*bucketCount P*B P j*W.card ∧
      (2^k)^2*W.card^2≤8*(2^j)^2*H.card ∧
      ∀ p∈H, (2^k)^2≤4*(2^j)*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := by
  have hc : 0<(overlapBand P j k).card := by
    by_contra! hz
    have hzero : (overlapBand P j k).card=0 := by omega
    rw [hzero,mul_zero] at hm
    omega
  obtain ⟨x,hx,a,ha,W,H,hW,hH,hsub,hes,hcard,hdense,hw⟩ := dense_block P j k hc
  have hX : (anchors P x).card≤2^(j+1) := by
    rw [anchor_card]
    exact (mem_filter.mp hx).2.2.le
  have hX' : (anchors P x).card≤2*2^j := by simpa [pow_succ,mul_comm] using hX
  have hD : (band P j).card*(2^j)^2≤B P j := by
    unfold B bandEnergy
    calc
      _ = ∑ _d ∈ band P j, (2^j)^2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun d hd => Nat.pow_le_pow_left (mem_filter.mp hd).2.1 2
  have hWpos : 0<W.card := by
    by_contra! hzero
    have hz : W.card=0 := by omega
    rw [hz,mul_zero] at hcard
    exact (Nat.not_le_of_lt (Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) hc)) hcard
  have hHpos : 0<H.card := by
    by_contra! hzero
    have hz : H.card=0 := by omega
    rw [hz,mul_zero] at hdense
    exact (Nat.not_le_of_lt (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide : 0<2))) (Nat.pow_pos hWpos))) hdense
  refine ⟨x,hx,a,ha,W,H,hW,hH,hsub,hes,card_pos.mp hWpos,card_pos.mp hHpos,?_,?_,?_⟩
  · calc
      _ ≤ 2^j*(bucketCount P*2^(k+1)*(overlapBand P j k).card) := Nat.mul_le_mul_left _ hm
      _ = (2*bucketCount P*2^j)*(2^k*(overlapBand P j k).card) := by rw [pow_succ]; ring
      _ ≤ (2*bucketCount P*2^j)*((band P j).card*(anchors P x).card*W.card) :=
        Nat.mul_le_mul_left _ hcard
      _ ≤ (2*bucketCount P*2^j)*((band P j).card*(2*2^j)*W.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX'))
      _ = (4*bucketCount P*W.card)*((band P j).card*(2^j)^2) := by ring
      _ ≤ (4*bucketCount P*W.card)*B P j := Nat.mul_le_mul_left _ hD
      _ = _ := by ring
  · calc
      _ ≤ 2*(anchors P x).card^2*H.card := hdense
      _ ≤ 2*(2*2^j)^2*H.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX' 2))
      _ = _ := by ring
  · intro p hp
    calc
      _ ≤ 2*(anchors P x).card*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := hw p hp
      _ ≤ 2*(2*2^j)*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX')
      _ = _ := by ring

theorem exact_terminal_scale (P : Finset G) {n ε C D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D) (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ j∈range (bucketCount P), ∃ t<T, ∃ z, ∃ k∈range (bucketCount P),
      Orbit P (j/T) j t z ∧ z+(j/T+1)*t≤j ∧
      retainedConstant ε C T*n^(7-ε*(charge T:ℝ))≤(B P z:ℝ) ∧
      4*bucketCount P*P.card^2 < B P z ∧
      substantial P z k (z-j/T) ∧
      0<offDiagonal P z ∧
      offDiagonal P z≤bucketCount P*2^(k+1)*(overlapBand P z k).card ∧
      (B P z)^4≤256*(bucketCount P)^6*P.card^4*E8 P*2^k ∧
      ((2:ℝ)^z)^2*(B P z:ℝ)^4 <
        512*(bucketCount P:ℝ)^6*(P.card:ℝ)^2*(E4 P:ℝ)*(E8 P:ℝ)*
          ((2:ℝ)^k)^2*((P.card:ℝ)^(1/(T:ℝ)))^2 := by
  have hn : 1≤n := (le_max_left _ _).trans hN
  obtain ⟨j,hj,hB,hcost,hm⟩ := source_envelopes P hn he hC hp hP hD h4 h8
  have ha : 0 < initialConstant ε := lt_min (by norm_num) (div_pos sourceFloor_pos (binConstant_pos he))
  have hbudget : ∀ t : ℕ, (j/T+1)*t≤j →
      (cost P)^(loss t)*(4*bucketCount P*P.card^2)<(B P j)^(4^t) := by
    intro t ht
    have htT := feasible_horizon hT ht
    have h := safe_round hn he.le htT.le hsmall ha (min_le_left _ _)
      (le_max_left _ _) (le_max_left _ _) (by positivity : (0:ℝ)≤cost P)
      (by positivity : (0:ℝ)≤(4*bucketCount P*P.card^2:ℕ)) hB hcost hm (dimension_gate he hN)
    exact_mod_cast h
  obtain ⟨t,z,ho,hh,_,k,hk,hpos,hmass,hlower,hsub⟩ := orbit_to_comity P (j/T) j hp hbudget
  have ht := feasible_horizon (j:=j) hT (by omega : (j/T+1)*t≤j)
  have hfloor := retained_floor P hn he ht.le ho hB hcost
  refine ⟨j,hj,t,ht,z,k,hk,ho,hh,hfloor,orbit_margin ho (hbudget t (by omega)),hsub,hpos,hmass,hlower,?_⟩
  exact (terminal_height_ratio P hsub).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (gap_scale P hT hp hj) 2) (by positivity))

/-- The original band energy bounds the size of the actual block. -/
theorem block_mass (P : Finset G) {j w : ℕ}
    (hlarge : 4*bucketCount P*P.card^2 < B P j)
    (hsize : (2^j)*offDiagonal P j≤4*bucketCount P*B P j*w) :
    (B P j:ℝ)≤32*(bucketCount P:ℝ)^3*(P.card:ℝ)*(2:ℝ)^j*(w:ℝ) := by
  have h₁ : (B P j:ℝ)^4≤64*(bucketCount P:ℝ)^4*(P.card:ℝ)^2*
      ((2:ℝ)^j)^4*(offDiagonal P j:ℝ)^2 := by
    exact_mod_cast (band_mass P j hlarge).2
  have h₂ : (2:ℝ)^j*(offDiagonal P j:ℝ)≤4*(bucketCount P:ℝ)*(B P j:ℝ)*(w:ℝ) := by
    exact_mod_cast hsize
  have hB : 0<(B P j:ℝ) := by exact_mod_cast (by omega : 0<B P j)
  have hs : (B P j:ℝ)^2≤8*(bucketCount P:ℝ)^2*(P.card:ℝ)*((2:ℝ)^j)^2*(offDiagonal P j:ℝ) := by
    apply le_of_not_gt
    intro h
    have h' := (pow_lt_pow_left₀ h (by positivity : 0≤8*(bucketCount P:ℝ)^2*(P.card:ℝ)*((2:ℝ)^j)^2*(offDiagonal P j:ℝ)) (n:=2) (by decide))
    nlinarith only [h₁,h']
  have hm : (B P j:ℝ)^2≤32*(bucketCount P:ℝ)^3*(P.card:ℝ)*(2:ℝ)^j*(w:ℝ)*(B P j:ℝ) := by
    calc
      _ ≤ _ := hs
      _ = (8*(bucketCount P:ℝ)^2*(P.card:ℝ)*(2:ℝ)^j)*((2:ℝ)^j*(offDiagonal P j:ℝ)) := by ring
      _ ≤ (8*(bucketCount P:ℝ)^2*(P.card:ℝ)*(2:ℝ)^j)*(4*(bucketCount P:ℝ)*(B P j:ℝ)*(w:ℝ)) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right (by simpa [pow_two] using hm) hB

/-- Cancel the source-scale energy and size envelopes to obtain a
lower bound on the product of block size and height. -/
theorem source_block_mass (P : Finset G) {n ε C : ℝ} {T j w : ℕ}
    (hn : 1≤n) (he : 0<ε) (hp : 0<P.card)
    (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hfloor : retainedConstant ε C T*n^(7-ε*(charge T:ℝ))≤(B P j:ℝ))
    (hlarge : 4*bucketCount P*P.card^2 < B P j)
    (hsize : (2^j)*offDiagonal P j≤4*bucketCount P*B P j*w) :
    retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)≤
      512*(binConstant ε)^3*(2:ℝ)^j*(w:ℝ) := by
  have hn0 : 0<n := by linarith
  have hA := binConstant_pos he
  have hJ := bin_bound P hn he hp hP
  have hmass := block_mass P hlarge hsize
  have hcoeff : 32*(bucketCount P:ℝ)^3*(P.card:ℝ)≤
      512*(binConstant ε)^3*n^(3+6*ε) := by
    calc
      _ ≤ 32*(binConstant ε*n^ε)^3*(16*n^(3+3*ε)) := by gcongr
      _ = _ := by
        rw [scale_pow n (binConstant ε) ε 3 hn0.le]
        conv_rhs => rw [show (3+6*ε)=ε*3+(3+3*ε) by ring,Real.rpow_add hn0]
        ring
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn0 (3+6*ε))
  calc
    _ = retainedConstant ε C T*n^(7-ε*(charge T:ℝ)) := by
      rw [mul_assoc,←Real.rpow_add hn0]
      congr 1
      ring
    _ ≤ _ := hfloor
    _ ≤ _ := hmass
    _ ≤ (512*(binConstant ε)^3*n^(3+6*ε))*(2:ℝ)^j*(w:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)
    _ = _ := by ring

/-- Ratios obtained from the same terminal class give a lower bound on
edge density, without dividing by a possibly empty block. -/
theorem source_block_density {a R p f : ℝ} {j k w h : ℕ}
    (hr : 0≤R) (hp : 0≤p) (hf : 0≤f) (hw : 0<w)
    (hratio : ((2:ℝ)^j)^2*a^4<R*((2:ℝ)^k)^2*p*f)
    (hdense : (2^k)^2*w^2≤8*(2^j)^2*h) :
    a^4*(w:ℝ)^2<8*R*(h:ℝ)*p*f := by
  have hw' : 0<(w:ℝ)^2 := by exact_mod_cast (Nat.pow_pos hw : 0<w^2)
  have hd : ((2:ℝ)^k)^2*(w:ℝ)^2≤8*((2:ℝ)^j)^2*(h:ℝ) := by exact_mod_cast hdense
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤((2:ℝ)^j)^2)
  calc
    _ = (((2:ℝ)^j)^2*a^4)*(w:ℝ)^2 := by ring
    _ < (R*((2:ℝ)^k)^2*p*f)*(w:ℝ)^2 := mul_lt_mul_of_pos_right hratio hw'
    _ = (R*p*f)*(((2:ℝ)^k)^2*(w:ℝ)^2) := by ring
    _ ≤ (R*p*f)*(8*((2:ℝ)^j)^2*(h:ℝ)) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

/-- Every actual edge has a popularity floor in the same source. -/
theorem source_edge_popularity {a R p f : ℝ} {j k m : ℕ}
    (hr : 0≤R) (hp : 0≤p) (hf : 0≤f)
    (hratio : ((2:ℝ)^j)^2*a^4<R*((2:ℝ)^k)^2*p*f)
    (hm : (2^k)^2≤4*(2^j)*m) :
    (2:ℝ)^j*a^4<4*R*(m:ℝ)*p*f := by
  have hm' : ((2:ℝ)^k)^2≤4*(2:ℝ)^j*(m:ℝ) := by exact_mod_cast hm
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(2:ℝ)^j)
  calc
    _ = ((2:ℝ)^j)^2*a^4 := by ring
    _ < _ := hratio
    _ = (R*p*f)*((2:ℝ)^k)^2 := by ring
    _ ≤ (R*p*f)*(4*(2:ℝ)^j*(m:ℝ)) := mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by ring

/-- Produce a single quantitative block with its exact original source
and its actual terminal class. This is the input for a robust trace,
not a claim that the entire spectrum has already been covered. -/
theorem source_quantitative_block (P : Finset G) {n ε C U D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D) (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ))
    (h4up : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ u : Piece P T, u.source=P ∧
      substantial u.source u.height u.overlapIndex (u.height-u.initial/T) ∧
      retainedConstant ε C T*n^(7-ε*(charge T:ℝ))≤(B u.source u.height:ℝ) ∧
      retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)≤
        512*(binConstant ε)^3*(2:ℝ)^u.height*(u.vertices.card:ℝ) ∧
      (retainedConstant ε C T)^4*(u.vertices.card:ℝ)^2 <
        8*(512*(binConstant ε)^6*16^2*U*C)*(u.edges.card:ℝ)*
          ((P.card:ℝ)^(1/(T:ℝ)))^2*n^((54+4*(charge T:ℝ))*ε) ∧
      (∀ e∈u.edges, (2:ℝ)^u.height*(retainedConstant ε C T)^4 <
        4*(512*(binConstant ε)^6*16^2*U*C)*
          (SpectrumDifferenceFibers.multiplicity P (e.1-e.2):ℝ)*
          ((P.card:ℝ)^(1/(T:ℝ)))^2*n^((54+4*(charge T:ℝ))*ε)) := by
  have hn : 1≤n := (le_max_left _ _).trans hN
  obtain ⟨j,hj,t,ht,z,k,hk,ho,hh,hfloor,hlarge,hsub,hpos,hm,hlower,hratio⟩ :=
    exact_terminal_scale P hT he hC hsmall hN hp hP hD h4 h8
  obtain ⟨x,hx,a,ha,W,H,hW,hH,hsubW,hsubH,hnW,hnH,hsize,hdense,hw⟩ :=
    dense_block_at P hpos hm
  let u : Piece P T := {
    source := P
    source_sub := Subset.rfl
    initial := j
    rounds := t
    height := z
    overlapIndex := k
    initial_mem := hj
    rounds_bound := ht
    overlap_mem := hk
    orbit := ho
    terminal := ⟨k,hk,hpos,hm,hlower,hsub⟩
    vertices := W
    edges := H
    vertices_sub := hsubW
    edges_sub := hsubH
    vertices_nonempty := hnW
    edges_nonempty := hnH
    size_bound := hsize
    density_bound := hdense
    multiplicity_bound := hw }
  have hs := source_block_mass P hn he hp hP hfloor hlarge hsize
  have hr := source_ratio P hn he hC hU hp hP h4up h8 hfloor hratio
  have hA := binConstant_pos he
  have hn0 : 0<n := by linarith
  have hden := source_block_density
    (by positivity : 0≤512*(binConstant ε)^6*16^2*U*C)
    (by positivity : 0≤((P.card:ℝ)^(1/(T:ℝ)))^2)
    (by positivity : 0≤n^((54+4*(charge T:ℝ))*ε))
    (card_pos.mpr hnW) hr hdense
  refine ⟨u,rfl,hsub,hfloor,hs,hden,?_⟩
  intro e he'
  exact source_edge_popularity
    (by positivity : 0≤512*(binConstant ε)^6*16^2*U*C)
    (by positivity : 0≤((P.card:ℝ)^(1/(T:ℝ)))^2)
    (by positivity : 0≤n^((54+4*(charge T:ℝ))*ε)) hr (hw e he')

#print axioms source_quantitative_block
#print axioms dense_block_at
#print axioms exact_terminal_scale
#print axioms block_mass
#print axioms source_block_mass
#print axioms source_block_density
#print axioms source_edge_popularity
end SpectrumBlockScale
