import PolygonBalancedVertexCount

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace PolygonMidlineAntipodes
open ReflectedAreaConvexity QuadrilateralEdgeStrip PentagonPairRestriction HexagonOppositePairs
open PolygonOddDirections PolygonDirectionCount PolygonCyclicPairing PolygonMidlineCrossing PolygonMidlineCount PolygonBalancedVertexCount

theorem positive_weight (x : ℝ) : signWeight x=1 ↔ 0<x := by
  unfold signWeight
  by_cases h : 0<x
  · simp [h]
  · by_cases h' : x<0 <;> simp [h,h']

theorem negative_weight (x : ℝ) : signWeight x= -1 ↔ x<0 := by
  unfold signWeight
  by_cases h : 0<x
  · simp [h,not_lt.mpr h.le]
  · by_cases h' : x<0 <;> simp [h,h']

theorem weight_step (x y : ℝ) (hx : x≠0) (hy : y≠0)
    (h : ¬(x<0 ∧ 0<y) ∧ ¬(0<x ∧ y<0)) :
    signWeight x=signWeight y := by
  rcases lt_or_gt_of_ne hx with h₁|h₁ <;> rcases lt_or_gt_of_ne hy with h₂|h₂
  · rw [(negative_weight x).mpr h₁,(negative_weight y).mpr h₂]
  · exact (h.1 ⟨h₁,h₂⟩).elim
  · exact (h.2 ⟨h₁,h₂⟩).elim
  · rw [(positive_weight x).mpr h₁,(positive_weight y).mpr h₂]

theorem interval_weight (s : ℕ → ℝ) (a d : ℕ)
    (hnz : ∀ b, a≤b → b≤a+d → s b≠0)
    (h : ∀ b, ¬(s b<0 ∧ 0<s (b+1)) ∧ ¬(0<s b ∧ s (b+1)<0)) :
    signWeight (s (a+d))=signWeight (s a) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh := ih (fun b hb hb' => hnz b hb (by omega))
    exact (weight_step _ _ (hnz (a+d) (by omega) (by omega)) (hnz (a+d+1) (by omega) (by omega)) (h (a+d))).symm.trans hh

/-- Two zeros divide a nonzero signed cycle into two arcs.
No strict sign crossing, together with equal positive and negative
counts, forces the zeros to be exactly half a cycle apart. -/
theorem zero_offset {n : ℕ} (s : Fin (n+3) → ℝ) (k : Fin (n+3)) (hk : k≠0)
    (hz : ∀ j,s j=0 ↔ j=0 ∨ j=k)
    (hcross : ∀ j, ¬(s j<0 ∧ 0<s (j+1)) ∧ ¬(0<s j ∧ s (j+1)<0))
    (hp : ∃ j,0<s j) (hn : ∃ j,s j<0)
    (hcard : (Finset.univ.filter (fun j=>0<s j)).card=(Finset.univ.filter (fun j=>s j<0)).card) :
    2*k.val=n+3 := by
  classical
  let t (a : ℕ) := s (Fin.ofNat (n+3) a)
  have ht (a : ℕ) : ¬(t a<0 ∧ 0<t (a+1)) ∧ ¬(0<t a ∧ t (a+1)<0) := by
    simpa only [t,ofNat_succ_eq] using hcross (Fin.ofNat (n+3) a)
  have hnzero (a : ℕ) (ha : a<n+3) (ha₀ : a≠0) (haK : a≠k.val) : t a≠0 := by
    intro he
    rcases (hz (Fin.ofNat (n+3) a)).mp he with h|h
    · have hh := congrArg Fin.val h
      change a%(n+3)=0 at hh
      rw [Nat.mod_eq_of_lt ha] at hh
      exact ha₀ hh
    · have hh := congrArg Fin.val h
      change a%(n+3)=k.val at hh
      rw [Nat.mod_eq_of_lt ha] at hh
      exact haK hh
  let A := signWeight (s 1)
  let B := signWeight (s (k+1))
  have hA (j : Fin (n+3)) (hj : 0<j ∧ j<k) : signWeight (s j)=A := by
    have hj₀ : 0<j.val := hj.1
    have hjk : j.val<k.val := hj.2
    have h := interval_weight t 1 (j.val-1) (fun a ha ha' =>
      hnzero a (by have := j.isLt; omega) (by omega) (by omega)) ht
    rw [show 1+(j.val-1)=j.val by omega] at h
    change signWeight (s (Fin.ofNat (n+3) j.val))=signWeight (s (Fin.ofNat (n+3) 1)) at h
    rw [show Fin.ofNat (n+3) j.val=j by simp] at h
    exact h
  have hB (j : Fin (n+3)) (hj : k<j) : signWeight (s j)=B := by
    have hjk : k.val<j.val := hj
    have h := interval_weight t (k.val+1) (j.val-(k.val+1)) (fun a ha ha' =>
      hnzero a (by have := j.isLt; omega) (by omega) (by omega)) ht
    rw [show k.val+1+(j.val-(k.val+1))=j.val by omega] at h
    change signWeight (s (Fin.ofNat (n+3) j.val))=signWeight (s (Fin.ofNat (n+3) (k.val+1))) at h
    rw [show Fin.ofNat (n+3) j.val=j by simp,ofNat_succ_eq,show Fin.ofNat (n+3) k.val=k by simp] at h
    exact h
  have harc (j : Fin (n+3)) (hne : s j≠0) : (0<j ∧ j<k) ∨ k<j := by
    have hj₀ : j≠0 := fun h => hne ((hz j).mpr (Or.inl h))
    have hjk : j≠k := fun h => hne ((hz j).mpr (Or.inr h))
    rcases lt_or_gt_of_ne hjk with h|h
    · exact Or.inl ⟨Fin.pos_iff_ne_zero.mpr hj₀,h⟩
    · exact Or.inr h
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hn
  have hpw := (positive_weight (s p)).mpr hp
  have hqw := (negative_weight (s q)).mpr hq
  have hsigns : (A=1 ∧ B= -1) ∨ (A= -1 ∧ B=1) := by
    rcases harc p (ne_of_gt hp) with hpa|hpb <;> rcases harc q (ne_of_lt hq) with hqa|hqb
    · have h₁ := hA p hpa; have h₂ := hA q hqa; omega
    · exact Or.inl ⟨(hA p hpa).symm.trans hpw,(hB q hqb).symm.trans hqw⟩
    · exact Or.inr ⟨(hA q hqa).symm.trans hqw,(hB p hpb).symm.trans hpw⟩
    · have h₁ := hB p hpb; have h₂ := hB q hqb; omega
  let L : Finset (Fin (n+3)) := Finset.Ioo 0 k
  let U : Finset (Fin (n+3)) := Finset.Ioi k
  let Pos := Finset.univ.filter (fun j=>0<s j)
  let Neg := Finset.univ.filter (fun j=>s j<0)
  have hcards : L.card=U.card := by
    rcases hsigns with ⟨ha,hb⟩|⟨ha,hb⟩
    · have heL : Pos=L := by
        ext j
        simp only [Pos,L,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioo]
        constructor
        · intro h; rcases harc j (ne_of_gt h) with h'|h'
          · exact h'
          · have hh := hB j h'; have hw := (positive_weight (s j)).mpr h; omega
        · intro hj; exact (positive_weight (s j)).mp ((hA j hj).trans ha)
      have heU : Neg=U := by
        ext j
        simp only [Neg,U,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioi]
        constructor
        · intro h; rcases harc j (ne_of_lt h) with h'|h'
          · have hh := hA j h'; have hw := (negative_weight (s j)).mpr h; omega
          · exact h'
        · intro hj; exact (negative_weight (s j)).mp ((hB j hj).trans hb)
      exact heL ▸ heU ▸ hcard
    · have heL : Neg=L := by
        ext j
        simp only [Neg,L,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioo]
        constructor
        · intro h; rcases harc j (ne_of_lt h) with h'|h'
          · exact h'
          · have hh := hB j h'; have hw := (negative_weight (s j)).mpr h; omega
        · intro hj; exact (negative_weight (s j)).mp ((hA j hj).trans ha)
      have heU : Pos=U := by
        ext j
        simp only [Pos,U,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioi]
        constructor
        · intro h; rcases harc j (ne_of_gt h) with h'|h'
          · have hh := hA j h'; have hw := (positive_weight (s j)).mpr h; omega
          · exact h'
        · intro hj; exact (positive_weight (s j)).mp ((hB j hj).trans hb)
      exact heL ▸ heU ▸ hcard.symm
  unfold L U at hcards
  rw [Fin.card_Ioo,Fin.card_Ioi] at hcards
  change k.val-0-1=n+3-1-k.val at hcards
  have hkp : 0<k.val := Fin.pos_iff_ne_zero.mpr hk
  have hkl := k.isLt
  omega

#print axioms positive_weight
#print axioms negative_weight
#print axioms weight_step
#print axioms interval_weight
#print axioms zero_offset

/-- The two original vertices on each balanced midline are exactly
opposite in the cyclic index, not merely a pair of admissible sites. -/
theorem strict_polygon_midline_antipodes {n : ℕ} (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hs : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) (i j l : Fin (n+3)) (hjl : j≠l)
    (hj : readLevel v i j=0) (hl : readLevel v i l=0) :
    l=j+Fin.ofNat (n+3) ((n+3)/2) := by
  classical
  let k := l-j
  have hk : k≠0 := by intro he; exact hjl (sub_eq_zero.mp he).symm
  have he : j+k=l := by unfold k; abel
  let R := Finset.univ.filter (fun x => readLevel v i x=0)
  have hR : R.card=2 := (strict_polygon_exact_midlines v C hC hc hint hs hedge hconst).1 i
  have hsub : ({j,l}:Finset (Fin (n+3))) ⊆ R := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
  have hset : ({j,l}:Finset (Fin (n+3)))=R :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hR,Finset.card_pair hjl])
  have hmem (x : Fin (n+3)) : readLevel v i x=0 ↔ x=j∨x=l := by
    have hh := congrArg (fun A : Finset (Fin (n+3))=>x∈A) hset.symm
    simpa [R] using hh
  let s (x : Fin (n+3)) := readLevel v i (j+x)
  have hz (x : Fin (n+3)) : s x=0 ↔ x=0∨x=k := by
    unfold s
    rw [hmem,← he]
    constructor
    · rintro (h|h)
      · exact Or.inl (add_left_cancel (h.trans (add_zero j).symm))
      · exact Or.inr (add_left_cancel h)
    · rintro (rfl|rfl)
      · exact Or.inl (add_zero j)
      · exact Or.inr rfl
  have hcross (x : Fin (n+3)) : ¬(s x<0 ∧ 0<s (x+1)) ∧ ¬(0<s x ∧ s (x+1)<0) := by
    unfold s; rw [← add_assoc]
    exact no_strict_midline_crossing v C hC hs hedge hc hint hconst i (j+x)
  have hpos : ∃ x,0<s x := by
    refine ⟨topSite v i-j,?_⟩
    have he' : j+(topSite v i-j)=topSite v i := by abel
    unfold s; rw [he']
    change 0<high v i-midLevel v i
    unfold midLevel; linarith [normal_range_positive v hs i]
  have hneg : ∃ x,s x<0 := by
    refine ⟨i-j,?_⟩
    have he' : j+(i-j)=i := by abel
    unfold s; rw [he']
    change low v i-midLevel v i<0
    unfold midLevel; linarith [normal_range_positive v hs i]
  have hcard := strict_polygon_midline_sign_counts v C hC hc hint hs hedge hconst i
  have hshift (f : Fin (n+3) → Prop) [DecidablePred f] :
      (Finset.univ.filter (fun x=>f (j+x))).card=(Finset.univ.filter f).card := by
    classical
    have hImage : (Finset.univ.filter (fun x=>f (j+x))).image (fun x=>j+x)=Finset.univ.filter f := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2⟩
      · intro hx
        have he' : j+(x-j)=x := by abel
        refine Finset.mem_image.mpr ⟨x-j,?_,he'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he']; exact (Finset.mem_filter.mp hx).2⟩
    rw [← hImage,Finset.card_image_of_injective _ (fun _ _ h=>add_left_cancel h)]
  have hcard' : (Finset.univ.filter (fun x=>0<s x)).card=(Finset.univ.filter (fun x=>s x<0)).card := by
    unfold s
    rw [hshift (fun x=>0<readLevel v i x),hshift (fun x=>readLevel v i x<0)]
    exact hcard
  have hd := zero_offset s k hk hz hcross hpos hneg hcard'
  have hk' : k=Fin.ofNat (n+3) ((n+3)/2) := by
    apply Fin.ext
    change k.val=((n+3)/2)%(n+3)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← hk']; exact he.symm

#print axioms strict_polygon_midline_antipodes

end PolygonMidlineAntipodes
