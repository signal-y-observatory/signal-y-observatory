import SpectrumPieceExtraction
import RestrictedGraphPaths

/-! Cover a fraction of an original block by retained popular offsets.
The target count is distinct points. The incidence identity counts exactly
the same original center/offset pairs from either coordinate. -/

namespace PopularOffsetCover

open Finset SpectrumPieceExtraction

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def targets (B R : Finset G) (q : G) : Finset G :=
  R.filter (fun y => y-q ∈ B)

theorem target_center_count (B R : Finset G) (q : G) :
    (targets B R q).card = (B.filter (fun x => x+q ∈ R)).card := by
  let S := B.filter (fun x => x+q ∈ R)
  have he : shift q S = targets B R q := by
    ext y
    rw [mem_shift]
    change y-q ∈ B.filter (fun x => x+q ∈ R) ↔ y ∈ R.filter (fun y => y-q ∈ B)
    simp [mem_filter,and_comm]
  rw [← he,card_shift]

theorem slice_offset_count (R K : Finset G) (x : G) :
    (R ∩ shift x K).card = (K.filter (fun q => x+q ∈ R)).card := by
  let S := K.filter (fun q => x+q ∈ R)
  have he : shift x S = R ∩ shift x K := by
    ext y
    rw [mem_shift,mem_inter,mem_shift]
    change y-x ∈ K.filter (fun q => x+q ∈ R) ↔ y ∈ R ∧ y-x ∈ K
    simp [mem_filter,add_comm x,and_comm]
  rw [← he,card_shift]

theorem incidence (B R K : Finset G) :
    (∑ q ∈ K, (targets B R q).card) = ∑ x ∈ B, (R ∩ shift x K).card := by
  simp only [target_center_count,slice_offset_count,card_filter]
  exact sum_comm

theorem retained_mass (B R D K : Finset G) {s : ℕ}
    (hpartition : R ∪ D = B)
    (hpop : ∀ q ∈ K, s ≤ MixedEnergyGraph.rep B q) :
    K.card*s ≤ (∑ q ∈ K, (targets B R q).card)+K.card*D.card := by
  have hcount (q : G) : MixedEnergyGraph.rep B q ≤ (targets B R q).card+D.card := by
    have hs : MixedEnergyGraph.representations B q ⊆ targets B R q ∪ D := by
      intro y hy
      obtain ⟨hyB,hq⟩ := mem_filter.mp hy
      rw [← hpartition] at hyB
      rcases mem_union.mp hyB with hR | hD
      · exact mem_union_left _ (mem_filter.mpr ⟨hR,hq⟩)
      · exact mem_union_right _ hD
    exact (card_le_card hs).trans (card_union_le _ _)
  calc
    _ = ∑ _q ∈ K, s := by simp
    _ ≤ ∑ q ∈ K, ((targets B R q).card+D.card) :=
      sum_le_sum fun q hq => (hpop q hq).trans (hcount q)
    _ = _ := by simp [sum_add_distrib]

def threshold (K : Finset G) (L : ℕ) : ℕ := K.card/(2*L)+1

/-- Select original centers until every residual slice is below the
    threshold. The selected pieces are disjoint, hence the center count
    is controlled; popularity forces the retained distinct target mass. -/
theorem cover_popular (B K : Finset G) {L s : ℕ}
    (hL : 0<L) (hK : K.Nonempty)
    (hsize : B.card ≤ L*s)
    (hpop : ∀ q ∈ K, s ≤ MixedEnergyGraph.rep B q) :
    ∃ X ⊆ B, ∃ D ⊆ B,
      D ⊆ X.biUnion (fun x => shift x K) ∧
      B.card ≤ 2*L*D.card ∧ X.card*K.card ≤ 2*L*B.card := by
  let m := threshold K L
  have hm : 0<m := by simp [m,threshold]
  obtain ⟨E⟩ := extract_nonempty (fun x => shift x K) hm B B
  let D := E.labels.biUnion E.piece
  have hDB : D ⊆ B := by
    intro p hp
    obtain ⟨x,hx,hpx⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp (E.piece_subset x hx hpx)).1
  have hd : (E.labels : Set G).PairwiseDisjoint E.piece := by
    intro x hx y hy hxy
    exact E.disjoint_pieces x hx y hy hxy
  have hcenterM : E.labels.card*m ≤ B.card := calc
    _ = ∑ _x ∈ E.labels, m := by simp
    _ ≤ ∑ x ∈ E.labels, (E.piece x).card := sum_le_sum E.large
    _ = D.card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hDB
  have hR : (∑ q ∈ K, (targets B E.rest q).card) ≤ B.card*(m-1) := by
    rw [incidence]
    calc
      _ ≤ ∑ _x ∈ B, (m-1) := sum_le_sum fun x hx => by
        have hh := E.small_rest x hx
        omega
      _ = _ := by simp
  have hround : 2*L*(m-1) ≤ K.card := by
    have hm' : m-1=K.card/(2*L) := by simp [m,threshold]
    rw [hm',Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hkmin : K.card ≤ 2*L*m := by
    have hp : 0<2*L := Nat.mul_pos (by decide) hL
    have hmod := Nat.mod_lt K.card hp
    have hdiv := Nat.mod_add_div K.card (2*L)
    dsimp [m,threshold]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hloss : 2*(B.card*(m-1)) ≤ K.card*s := calc
    _ ≤ 2*((L*s)*(m-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsize)
    _ = (2*L*(m-1))*s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hround
  have hmass := retained_mass B E.rest D K E.partition hpop
  have hmass' : K.card*s ≤ B.card*(m-1)+K.card*D.card :=
    hmass.trans (Nat.add_le_add_right hR _)
  have hD2 : K.card*s ≤ K.card*(2*D.card) := by
    calc
      _ ≤ 2*(K.card*D.card) := by omega
      _ = _ := by ring
  have hD3 := Nat.le_of_mul_le_mul_left hD2 (card_pos.mpr hK)
  refine ⟨E.labels,E.labels_subset,D,hDB,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,hpx⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨x,hx,(mem_inter.mp (E.piece_subset x hx hpx)).2⟩
  · exact hsize.trans (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left L hD3)
  · calc
      _ ≤ E.labels.card*(2*L*m) := Nat.mul_le_mul_left _ hkmin
      _ = 2*L*(E.labels.card*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcenterM

#print axioms cover_popular

/-- Bind the graph extraction and block cover without exchanging the
    source offsets. The relative popular-pool bound remains an input. -/
theorem extract_and_cover (B C : Finset G) {L R P s : ℕ}
    (hB : B.Nonempty) (hC : C.Nonempty) (hL : 0<L) (hP : 0<P)
    (henergy : B.card*C.card^2 ≤ L*MixedEnergyGraph.energy B C)
    (hpool : (MixedEnergyGraph.popular B (MixedEnergyGraph.threshold B L)).card ≤ R*C.card)
    (hpop : ∀ q ∈ C, s ≤ MixedEnergyGraph.rep B q)
    (hsize : B.card ≤ P*s) :
    ∃ T ⊆ C, ∃ X ⊆ B, ∃ D ⊆ B,
      C.card ≤ 16*L*T.card ∧
      (RestrictedGraphPaths.differences T).card ≤ 131072*(2*L)^6*R^4*T.card ∧
      D ⊆ X.biUnion (fun x => shift x T) ∧
      B.card ≤ 2*P*D.card ∧ X.card*T.card ≤ 2*P*B.card := by
  obtain ⟨T,hT,hkeep,hdiff⟩ := RestrictedGraphPaths.extract_from_mixed_graph B C hB hC hL henergy hpool
  have hTpos : T.Nonempty := by
    apply card_pos.mp
    by_contra! hh
    have hzero : T.card=0 := by omega
    rw [hzero,mul_zero] at hkeep
    exact (Nat.not_le_of_lt (card_pos.mpr hC)) hkeep
  obtain ⟨X,hX,D,hD,hcover,hmass,hcount⟩ :=
    cover_popular B T hP hTpos hsize (fun q hq => hpop q (hT hq))
  refine ⟨T,hT,X,hX,D,hD,?_,hdiff,hcover,hmass,hcount⟩
  simpa only [← Nat.mul_assoc,show 8*2=16 by decide] using hkeep

#print axioms extract_and_cover

end PopularOffsetCover
