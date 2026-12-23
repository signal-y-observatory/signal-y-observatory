import SpectrumTerminalScale

/-! Bateman–Katz §6.7: pass from substantial common-anchor overlap to
a dense block of the original spectrum by two exact pigeonhole moves
and a Cauchy–Schwarz count on a single retained anchor set. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumHeightOrbit
namespace SpectrumDenseBlock

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def row (P : Finset G) (j k : ℕ) (x : G) : Finset G :=
  (band P j).filter fun y => (x,y) ∈ overlapBand P j k

theorem row_total (P : Finset G) (j k : ℕ) :
    ∑ x ∈ band P j, (row P j k x).card = (overlapBand P j k).card := by
  have hs : overlapBand P j k ⊆ band P j ×ˢ band P j := by
    intro p hp
    have h := SpectrumOverlapBand.band_bounds P j k p hp
    exact mem_product.mpr ⟨h.1,h.2.1⟩
  have he : (band P j ×ˢ band P j).filter (fun p => p∈overlapBand P j k) =
      overlapBand P j k := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right,fun hp => ⟨hs hp,hp⟩⟩
  conv_rhs => rw [←he,card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl
  intro x hx
  rw [row,card_eq_sum_ones,sum_filter]

theorem choose_row (P : Finset G) (j k : ℕ)
    (h : 0<(overlapBand P j k).card) :
    ∃ x∈band P j,
      (overlapBand P j k).card≤(band P j).card*(row P j k x).card := by
  have hn : (band P j).Nonempty := by
    obtain ⟨p,hp⟩ := card_pos.mp h
    exact ⟨p.1,(SpectrumOverlapBand.band_bounds P j k p hp).1⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image (band P j) (fun x => (row P j k x).card) hn
  refine ⟨x,hx,?_⟩
  rw [←row_total]
  calc
    _ ≤ ∑ _y ∈ band P j, (row P j k x).card := sum_le_sum hmax
    _ = _ := by simp [mul_comm]

def atAnchor (P : Finset G) (Y : Finset G) (a : ↥P) : Finset G :=
  Y.filter fun y => a∈anchors P y

def restricted (P : Finset G) (X : Finset ↥P) (y y' : G) : Finset ↥P :=
  X ∩ anchors P y ∩ anchors P y'

omit [Fintype G] in
theorem incidence_total (P : Finset G) (X : Finset ↥P) (Y : Finset G) :
    ∑ a ∈ X, (atAnchor P Y a).card = ∑ y ∈ Y, (X ∩ anchors P y).card := by
  simp_rw [atAnchor,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  have he : X ∩ anchors P y = X.filter (fun a => a∈anchors P y) := by ext a; simp
  rw [he,sum_filter]

theorem choose_anchor (P : Finset G) (j k : ℕ) {x : G} (hx : x∈band P j) :
    ∃ a∈anchors P x,
      2^k*(row P j k x).card≤(anchors P x).card*(atAnchor P (row P j k x) a).card := by
  have hxpos : 0<(anchors P x).card := by
    rw [anchor_card]
    have h := (mem_filter.mp hx).2.1
    exact lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) h
  obtain ⟨a,ha,hmax⟩ := exists_max_image (anchors P x)
    (fun a => (atAnchor P (row P j k x) a).card) (card_pos.mp hxpos)
  refine ⟨a,ha,?_⟩
  calc
    _ = ∑ _y ∈ row P j k x, 2^k := by simp [mul_comm]
    _ ≤ ∑ y ∈ row P j k x, ((anchors P x) ∩ anchors P y).card := by
      apply sum_le_sum
      intro y hy
      exact (SpectrumOverlapBand.band_bounds P j k (x,y) (mem_filter.mp hy).2).2.2.2.1
    _ = ∑ b ∈ anchors P x, (atAnchor P (row P j k x) b).card := (incidence_total P _ _).symm
    _ ≤ ∑ _b ∈ anchors P x, (atAnchor P (row P j k x) a).card := sum_le_sum hmax
    _ = _ := by simp

omit [Fintype G] in
/-- Exact pair-count identity, now on one fixed anchor set X. -/
theorem restricted_total (P : Finset G) (X : Finset ↥P) (Y : Finset G) :
    ∑ p ∈ Y ×ˢ Y, (restricted P X p.1 p.2).card =
    ∑ a ∈ X, (atAnchor P Y a).card^2 := by
  have hcard (y y' : G) : (restricted P X y y').card =
      ∑ a ∈ X, if a∈anchors P y ∧ a∈anchors P y' then 1 else 0 := by
    rw [restricted,card_eq_sum_ones,←sum_filter]
    congr 1
    ext a
    simp
  rw [sum_product]
  simp_rw [hcard]
  calc
    _ = ∑ y ∈ Y, ∑ a ∈ X, ∑ y' ∈ Y,
      (if a∈anchors P y ∧ a∈anchors P y' then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro y hy
        exact sum_comm
    _ = ∑ a ∈ X, ∑ y ∈ Y, ∑ y' ∈ Y,
      (if a∈anchors P y ∧ a∈anchors P y' then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      rw [atAnchor,card_eq_sum_ones,sum_filter,pow_two,sum_mul_sum]
      apply sum_congr rfl
      intro y hy
      apply sum_congr rfl
      intro y' hy'
      by_cases h : a∈anchors P y <;> by_cases h' : a∈anchors P y' <;> simp [h,h']

def denseOffsets (P : Finset G) (X : Finset ↥P) (Y : Finset G) (q : ℕ) :
    Finset (G × G) :=
  (Y ×ˢ Y).filter fun p => q^2≤2*X.card*(restricted P X p.1 p.2).card

omit [Fintype G] in
theorem dense_count (P : Finset G) (X : Finset ↥P) (Y : Finset G) (q : ℕ)
    (h : ∀ y∈Y, q≤(X∩anchors P y).card) :
    q^2*Y.card^2≤2*X.card^2*(denseOffsets P X Y q).card := by
  have hi : q*Y.card≤∑ a ∈ X, (atAnchor P Y a).card := by
    rw [incidence_total]
    calc
      _ = ∑ _y ∈ Y, q := by simp [mul_comm]
      _ ≤ _ := sum_le_sum h
  have hc : (∑ a ∈ X, (atAnchor P Y a).card)^2 ≤
      X.card*(∑ a ∈ X, (atAnchor P Y a).card^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) X 1
      (fun a => (atAnchor P Y a).card)
  rw [←restricted_total] at hc
  have hl : q^2*Y.card^2≤X.card*(∑ p ∈ Y ×ˢ Y, (restricted P X p.1 p.2).card) := by
    rw [←mul_pow]
    exact (Nat.pow_le_pow_left hi 2).trans hc
  let H := denseOffsets P X Y q
  let L := (Y ×ˢ Y).filter fun p => ¬q^2≤2*X.card*(restricted P X p.1 p.2).card
  have hp : 2*X.card*(∑ p ∈ Y ×ˢ Y, (restricted P X p.1 p.2).card) =
      ∑ p ∈ Y ×ˢ Y, 2*X.card*(restricted P X p.1 p.2).card := by rw [mul_sum]
  have hpart : (∑ p ∈ H, 2*X.card*(restricted P X p.1 p.2).card) +
      (∑ p ∈ L, 2*X.card*(restricted P X p.1 p.2).card) =
      ∑ p ∈ Y ×ˢ Y, 2*X.card*(restricted P X p.1 p.2).card := by
    exact sum_filter_add_sum_filter_not _ _ _
  have hH : (∑ p ∈ H, 2*X.card*(restricted P X p.1 p.2).card) ≤
      2*X.card^2*H.card := by
    calc
      _ ≤ ∑ _p ∈ H, 2*X.card*X.card := by
        apply sum_le_sum
        intro p _
        apply Nat.mul_le_mul_left
        apply card_le_card
        exact (inter_subset_left).trans inter_subset_left
      _ = _ := by simp [pow_two]; ring
  have hL : (∑ p ∈ L, 2*X.card*(restricted P X p.1 p.2).card) ≤ q^2*Y.card^2 := by
    calc
      _ ≤ ∑ _p ∈ L, q^2 := by
        apply sum_le_sum
        intro p hp
        exact (lt_of_not_ge (mem_filter.mp hp).2).le
      _ = q^2*L.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        have hlcard : L.card≤(Y ×ˢ Y).card := card_le_card (filter_subset _ _)
        simpa only [card_product,pow_two] using hlcard)
  have htwice : 2*(q^2*Y.card^2) ≤
      (∑ p ∈ H, 2*X.card*(restricted P X p.1 p.2).card) +
      (∑ p ∈ L, 2*X.card*(restricted P X p.1 p.2).card) := by
    rw [hpart,←hp,mul_assoc]
    exact Nat.mul_le_mul_left 2 hl
  change q^2*Y.card^2≤2*X.card^2*H.card
  omega

/-- The original addresses are obtained by one locked affine reflection
about the selected anchor. No new spectrum point is inserted. -/
def block (a : G) (Y : Finset G) : Finset G := Y.image fun y => a-y

def blockEdges (a : G) (H : Finset (G × G)) : Finset (G × G) :=
  H.image fun p => (a-p.2,a-p.1)

omit [Fintype G] in
theorem block_card (a : G) (Y : Finset G) : (block a Y).card=Y.card := by
  apply card_image_of_injective
  intro y y' h
  exact sub_right_inj.mp h

omit [Fintype G] in
theorem edges_card (a : G) (H : Finset (G × G)) :
    (blockEdges a H).card=H.card := by
  apply card_image_of_injective
  intro p p' h
  exact Prod.ext (sub_right_inj.mp (congrArg Prod.snd h))
    (sub_right_inj.mp (congrArg Prod.fst h))

omit [Fintype G] in
theorem block_subset (P : Finset G) (Y : Finset G) (a : ↥P) :
    block (a:G) (atAnchor P Y a) ⊆ P := by
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp (mem_filter.mp hy).2).2

theorem block_edge_witness (P : Finset G) (X : Finset ↥P) (Y : Finset G)
    (q : ℕ) (a : G) (p : G × G)
    (hp : p∈blockEdges a (denseOffsets P X Y q)) :
    p∈block a Y ×ˢ block a Y ∧
    q^2≤2*X.card*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := by
  obtain ⟨⟨y,y'⟩,hy,rfl⟩ := mem_image.mp hp
  obtain ⟨hmem,hcount⟩ := mem_filter.mp hy
  obtain ⟨hy1,hy2⟩ := mem_product.mp hmem
  refine ⟨mem_product.mpr ⟨mem_image.mpr ⟨y',hy2,rfl⟩,mem_image.mpr ⟨y,hy1,rfl⟩⟩,?_⟩
  have hsub : restricted P X y y' ⊆ common P y y' := by
    intro u hu
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hu).1).2,(mem_inter.mp hu).2⟩
  have hdiff : (a-y')-(a-y)=y-y' := by abel
  rw [hdiff]
  exact hcount.trans (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (shared_le_multiplicity P y y')))

/-- Finite form of the dense-block step. Both selections retain the
actual witness sets. Bounds are expressed without rounding or division. -/
theorem dense_block (P : Finset G) (j k : ℕ)
    (h : 0<(overlapBand P j k).card) :
    ∃ x∈band P j, ∃ a∈anchors P x, ∃ B H,
      B=block (a:G) (atAnchor P (row P j k x) a) ∧
      H=blockEdges (a:G) (denseOffsets P (anchors P x) (atAnchor P (row P j k x) a) (2^k)) ∧
      B⊆P ∧ H⊆B ×ˢ B ∧
      2^k*(overlapBand P j k).card≤
        (band P j).card*(anchors P x).card*B.card ∧
      (2^k)^2*B.card^2≤2*(anchors P x).card^2*H.card ∧
      ∀ p∈H, (2^k)^2≤2*(anchors P x).card*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := by
  obtain ⟨x,hx,hrow⟩ := choose_row P j k h
  obtain ⟨a,ha,hanchor⟩ := choose_anchor P j k hx
  let Y := atAnchor P (row P j k x) a
  let B := block (a:G) Y
  let H := blockEdges (a:G) (denseOffsets P (anchors P x) Y (2^k))
  have hc : ∀ y∈Y, 2^k≤((anchors P x)∩anchors P y).card := by
    intro y hy
    exact (SpectrumOverlapBand.band_bounds P j k (x,y) (mem_filter.mp (mem_filter.mp hy).1).2).2.2.2.1
  have hd := dense_count P (anchors P x) Y (2^k) hc
  have hb : B.card=Y.card := block_card _ _
  have hh : H.card=(denseOffsets P (anchors P x) Y (2^k)).card := edges_card _ _
  refine ⟨x,hx,a,ha,B,H,rfl,rfl,block_subset P _ a,?_,?_,?_,?_⟩
  · intro p hp
    exact (block_edge_witness P _ Y _ _ p hp).1
  · rw [hb]
    calc
      _ ≤ 2^k*((band P j).card*(row P j k x).card) := Nat.mul_le_mul_left _ hrow
      _ = (band P j).card*(2^k*(row P j k x).card) := by ring
      _ ≤ (band P j).card*((anchors P x).card*Y.card) := Nat.mul_le_mul_left _ hanchor
      _ = _ := by ring
  · rw [hb,hh]
    exact hd
  · intro p hp
    exact (block_edge_witness P _ Y _ _ p hp).2

/-- On the actual terminal class, the two pigeonhole counts and the
restricted pair density give three explicit bounds. In particular,
the density is governed by the overlap-to-height ratio q/r. -/
theorem terminal_dense_block (P : Finset G) {gap j : ℕ}
    (hterm : terminalOverlap P gap j) :
    ∃ k∈range (bucketCount P), ∃ x∈band P j, ∃ a∈anchors P x, ∃ W H,
      W=block (a:G) (atAnchor P (row P j k x) a) ∧
      H=blockEdges (a:G) (denseOffsets P (anchors P x) (atAnchor P (row P j k x) a) (2^k)) ∧
      W⊆P ∧ H⊆W ×ˢ W ∧ W.Nonempty ∧ H.Nonempty ∧
      (2^j)*offDiagonal P j≤4*bucketCount P*B P j*W.card ∧
      (2^k)^2*W.card^2≤8*(2^j)^2*H.card ∧
      ∀ p∈H, (2^k)^2≤4*(2^j)*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := by
  obtain ⟨k,hk,hpos,hm,_,_⟩ := hterm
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
  refine ⟨k,hk,x,hx,a,ha,W,H,hW,hH,hsub,hes,card_pos.mp hWpos,card_pos.mp hHpos,?_,?_,?_⟩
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

/-- The finite-horizon source certificate now produces a nonempty
original-spectrum block and its actual edges, not a hypothetical
new set at the terminal height. -/
theorem eventual_source_block (P : Finset G) {n ε C D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C)
    (hsmall : ε*(SpectrumOrbitBudget.penalty T:ℝ)≤1/2)
    (hN : SpectrumOrbitBudget.dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D) (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ j∈range (bucketCount P), ∃ t<T, ∃ z, ∃ k∈range (bucketCount P),
      ∃ W H, Orbit P (j/T) j t z ∧ terminalOverlap P (j/T) z ∧
      W⊆P ∧ H⊆W ×ˢ W ∧ W.Nonempty ∧ H.Nonempty ∧
      (2^z)*offDiagonal P z≤4*bucketCount P*B P z*W.card ∧
      (2^k)^2*W.card^2≤8*(2^z)^2*H.card ∧
      ∀ p∈H, (2^k)^2≤4*(2^z)*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := by
  obtain ⟨j,hj,t,ht,z,ho,_,_,hterm⟩ :=
    SpectrumOrbitBudget.eventual_source_orbit P hT he hC hsmall hN hp hP hD h4 h8
  obtain ⟨k,hk,x,hx,a,ha,W,H,hW,hH,hsub,hes,hnW,hnH,hsize,hdense,hw⟩ :=
    terminal_dense_block P hterm
  exact ⟨j,hj,t,ht,z,k,hk,W,H,ho,hterm,hsub,hes,hnW,hnH,hsize,hdense,hw⟩

#print axioms eventual_source_block
#print axioms terminal_dense_block
#print axioms dense_block
#print axioms block_edge_witness
#print axioms choose_row
#print axioms choose_anchor
#print axioms restricted_total
#print axioms dense_count
end SpectrumDenseBlock
