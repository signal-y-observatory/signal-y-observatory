import PolygonDirectionCount
import Mathlib.Order.Interval.Finset.Fin

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace PolygonCyclicPairing
open ReflectedAreaConvexity QuadrilateralEdgeStrip PentagonPairRestriction HexagonOppositePairs PolygonOddDirections PolygonDirectionCount

variable {n : ℕ}

theorem ofNat_succ_eq {m : ℕ} [NeZero m] (a : ℕ) :
    Fin.ofNat m (a+1)=Fin.ofNat m a+1 := by
  apply Fin.ext
  change (a+1)%m=(a%m+1%m)%m
  exact Nat.add_mod a 1 m


/-- The turn between two consecutive original edges is strictly positive. -/
theorem turn_positive (v : Fin (n+3) → P) (hs : strictSides v) (i : Fin (n+3)) :
    0 < det2 (edgeVector v i) (edgeVector v (i+1)) := by
  have h₁ : i+2≠i := fun h => PolygonOddDirections.two_ne_zero (add_left_cancel (h.trans (add_zero i).symm))
  have h₂ : i+2≠i+1 := fun h => two_ne_one (add_left_cancel h)
  have hp := hs i (i+2) h₁ h₂
  unfold edgeVector
  rw [add_assoc,show (1:Fin (n+3))+1=2 by rfl]
  convert hp using 1
  unfold tri det2; simp; ring

/-- A linear reading that increases then decreases at a vertex is
maximal there, because the two supporting halfplanes bound the body. -/
theorem local_max_global (v : Fin (n+3) → P) (hs : strictSides v)
    (L : P →ₗ[ℝ] ℝ) (i : Fin (n+3))
    (ha : 0 < L (edgeVector v i)) (hb : L (edgeVector v (i+1)) < 0) :
    ∀ j, L (v j) ≤ L (v (i+1)) := by
  intro j
  let a := edgeVector v i
  let b := edgeVector v (i+1)
  let w := v j-v (i+1)
  have hd : 0 < det2 a b := turn_positive v hs i
  have hx : 0≤det2 a w := by
    by_cases hj : j=i
    · subst j; unfold a w edgeVector det2; simp; ring_nf; exact le_rfl
    by_cases hj' : j=i+1
    · subst j; simp [w,det2]
    have hp := hs i j hj hj'
    have he : det2 a w=tri (v i) (v (i+1)) (v j) := by unfold a w edgeVector tri det2; simp; ring
    rw [he]; exact hp.le
  have hy : 0≤det2 b w := by
    by_cases hj : j=i+1
    · subst j; simp [w,det2]
    by_cases hj' : j=i+1+1
    · subst j; unfold b w edgeVector det2; simp; ring_nf; exact le_rfl
    exact (hs (i+1) j hj hj').le
  have hvec : (det2 a b) • w = (-(det2 b w)) • a + (det2 a w) • b := by
    apply Prod.ext <;> simp [det2,smul_eq_mul] <;> ring
  have he := congrArg L hvec
  rw [map_smul,map_add,map_smul,map_smul] at he
  simp only [smul_eq_mul] at he
  have hnon : det2 a b * L w ≤ 0 := by
    rw [he]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
      (mul_nonpos_of_nonneg_of_nonpos hx hb.le)
  have hw : L w ≤ 0 := nonpos_of_mul_nonpos_right hnon hd
  simp [w,map_sub] at hw
  linarith

theorem normal_edge_read (v : Fin (n+3) → P) (i j : Fin (n+3)) :
    normal v i (v (j+1))-normal v i (v j) = det2 (edgeVector v i) (edgeVector v j) := by
  change _=normal v i (v (j+1)-v j)
  rw [map_sub]

/-- For distinct parallel supporting edges, the opposite edge is the
entire maximal face in the first edge's normal reading. -/
theorem opposite_high_face (v : Fin (n+3) → P) (hs : strictSides v)
    (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (i k : Fin (n+3)) (hik : i≠k) (hp : Parallel v i k) :
    ∀ j, normal v i (v j) ≤ normal v i (v k) ∧
      (normal v i (v j)=normal v i (v k) ↔ j=k ∨ j=k+1) := by
  obtain ⟨r,hr,he⟩ := parallel_negative v hs hedge i k hik hp
  have hscale (z : P) : normal v k z=r*normal v i z := by
    change det2 (edgeVector v k) z=_
    rw [he]; change det2 (r • edgeVector v i) z=r*det2 (edgeVector v i) z
    unfold det2; simp [smul_eq_mul]; ring
  intro j
  have hmin := (original_normal_bounds v hs k j).1
  unfold low at hmin
  rw [hscale,hscale] at hmin
  refine ⟨(mul_le_mul_left_of_neg hr).mp hmin,?_⟩
  constructor
  · intro hh
    by_contra! hh'
    have hstrict := hs k j hh'.1 hh'.2
    rw [← normal_diff,hscale,hscale,hh] at hstrict
    linarith
  · rintro (rfl|h)
    · rfl
    · rw [h]
      have eq := normal_edge_eq v k
      rw [hscale,hscale] at eq
      exact mul_left_cancel₀ (ne_of_lt hr) eq

/-- No consecutive nonparallel edge readings can turn from positive
to negative. A strict local maximum would be on the opposite edge,
where at least one of the two increments must vanish. -/
theorem no_positive_negative (v : Fin (n+3) → P) (hs : strictSides v)
    (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (i k : Fin (n+3)) (hik : i≠k) (hp : Parallel v i k) (j : Fin (n+3)) :
    ¬(0 < det2 (edgeVector v i) (edgeVector v j) ∧
      det2 (edgeVector v i) (edgeVector v (j+1)) < 0) := by
  rintro ⟨ha,hb⟩
  have hm := local_max_global v hs (normal v i) j ha hb k
  have hh := opposite_high_face v hs hedge i k hik hp (j+1)
  have hEq := le_antisymm hh.1 hm
  rcases hh.2.mp hEq with he|he
  · rw [he] at hb
    change det2 (edgeVector v i) (edgeVector v k)=0 at hp
    linarith
  · have he' : j=k := add_right_cancel he
    rw [he'] at ha
    change det2 (edgeVector v i) (edgeVector v k)=0 at hp
    linarith

/-- Negated reading: a strict local minimum cannot occur between
two nonzero increments of opposite signs either. -/
theorem no_negative_positive (v : Fin (n+3) → P) (hs : strictSides v)
    (i j : Fin (n+3)) :
    ¬(det2 (edgeVector v i) (edgeVector v j) < 0 ∧
      0 < det2 (edgeVector v i) (edgeVector v (j+1))) := by
  rintro ⟨ha,hb⟩
  have hm := local_max_global v hs (-(normal v i)) j (by change 0 < -det2 (edgeVector v i) (edgeVector v j); linarith) (by change -det2 (edgeVector v i) (edgeVector v (j+1)) < 0; linarith) i
  simp only [LinearMap.neg_apply,neg_le_neg_iff] at hm
  have hmin := (original_normal_bounds v hs i (j+1)).1
  unfold low at hmin
  have he : normal v i (v (j+1))=normal v i (v i) := le_antisymm hm hmin
  by_cases h₁ : j+1=i
  · rw [h₁] at hb; unfold det2 at hb; linarith
  by_cases h₂ : j+1=i+1
  · have hj : j=i := add_right_cancel h₂
    rw [hj] at ha; unfold det2 at ha; linarith
  have ht := hs i (j+1) h₁ h₂
  rw [← normal_diff,he,sub_self] at ht
  exact (lt_irrefl 0 ht)

/-- Exact central symmetry follows from equality (not just
proportionality) of the two opposite edge displacement vectors. -/
theorem opposite_displacement_center {m : ℕ} [NeZero m] (v : Fin m → P) (s : Fin m)
    (h : ∀ i, v (i+s+1)-v (i+s)= -(v (i+1)-v i)) :
    ∀ i, v i+v (i+s)=v 0+v s := by
  have step (i : Fin m) : v (i+1)+v (i+1+s)=v i+v (i+s) := by
    have hh := h i
    have he : (v (i+s+1)-v (i+s))+(v (i+1)-v i)=0 := by rw [hh,neg_add_cancel]
    have he' := congrArg (fun x : P => x+(v i+v (i+s))) he
    rw [zero_add] at he'
    rw [show i+1+s=i+s+1 by abel]
    calc
      _ = (v (i+s+1)-v (i+s))+(v (i+1)-v i)+(v i+v (i+s)) := by abel
      _ = _ := he'
  have hrec (k : ℕ) : v (Fin.ofNat m k)+v (Fin.ofNat m k+s)=v 0+v s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ofNat_succ_eq]
      rw [step,ih]
  intro i
  simpa using hrec i.val

#print axioms ofNat_succ_eq
#print axioms turn_positive
#print axioms local_max_global
#print axioms normal_edge_read
#print axioms opposite_high_face
#print axioms no_positive_negative
#print axioms no_negative_positive
#print axioms opposite_displacement_center

/-- Between consecutive zero readings the sign is fixed. -/
theorem sign_interval (s : ℕ → ℝ) (a d : ℕ)
    (hstart : 0 < s a) (hnz : ∀ j, a≤j → j≤a+d → s j≠0)
    (hcross : ∀ j, ¬(0<s j ∧ s (j+1)<0)) : 0<s (a+d) := by
  induction d with
  | zero => simpa using hstart
  | succ d ih =>
    have hp := ih (fun j hj hj' => hnz j hj (by omega))
    have hne := hnz (a+d+1) (by omega) (by omega)
    have hnot := fun h => hcross (a+d) ⟨hp,h⟩
    have hge := le_of_not_gt hnot
    exact lt_of_le_of_ne hge (Ne.symm hne)

/-- A direction and its unique opposite determine the two monotone
arcs of the polygon. All intervening increments are strictly positive
on the first arc and strictly negative on the second. -/
theorem signed_arcs (v : Fin (n+3) → P) (hs : strictSides v)
    (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (i k : Fin (n+3)) (hk : k≠0) (hp : Parallel v i (i+k)) :
    ∀ j : Fin (n+3),
      (0<det2 (edgeVector v i) (edgeVector v (i+j)) ↔ 0<j ∧ j<k) ∧
      (det2 (edgeVector v i) (edgeVector v (i+j))<0 ↔ k<j) := by
  let s (j : Fin (n+3)) := det2 (edgeVector v i) (edgeVector v (i+j))
  have hik : i≠i+k := by intro e; exact hk (add_left_cancel (e.symm.trans (add_zero i).symm))
  have hzero (j : Fin (n+3)) : s j=0 ↔ j=0 ∨ j=k := by
    constructor
    · intro h
      by_contra! hn
      have hij : i≠i+j := by intro e; exact hn.1 (add_left_cancel (e.symm.trans (add_zero i).symm))
      exact no_three_parallel v hs hedge i (i+k) (i+j) hik hij (fun e=>hn.2 (add_left_cancel e).symm) hp h
    · rintro (rfl|rfl)
      · unfold s; rw [add_zero]; unfold det2; ring
      · exact hp
  have hpos : 0<s 1 := turn_positive v hs i
  obtain ⟨r,hr,he⟩ := parallel_negative v hs hedge i (i+k) hik hp
  have hneg : s (k+1)<0 := by
    have ht := turn_positive v hs (i+k)
    rw [he] at ht
    have hEq : det2 (r • edgeVector v i) (edgeVector v (i+k+1)) = r*s (k+1) := by
      unfold s det2; rw [add_assoc]; simp [smul_eq_mul]; ring
    rw [hEq] at ht
    exact neg_of_mul_pos_right ht hr.le
  have hkpos : 0<k.val := by
    exact Fin.pos_iff_ne_zero.mpr hk
  have hklt : k.val+1<n+3 := by
    by_contra! h
    have hval : k.val+1=n+3 := by have := k.isLt; omega
    have hEq : k+1=0 := by
      apply Fin.ext
      change (k.val+1)%(n+3)=0
      rw [hval,Nat.mod_self]
    rw [hEq,(hzero 0).mpr (Or.inl rfl)] at hneg
    exact (lt_irrefl 0 hneg)
  have hcross (j : Fin (n+3)) : ¬(0<s j ∧ s (j+1)<0) := by
    unfold s; rw [← add_assoc]
    exact no_positive_negative v hs hedge i (i+k) hik hp (i+j)
  have hcross' (j : Fin (n+3)) : ¬(s j<0 ∧ 0<s (j+1)) := by
    unfold s; rw [← add_assoc]
    exact no_negative_positive v hs i (i+j)
  let t (a : ℕ) := s (Fin.ofNat (n+3) a)
  have htpos : 0<t 1 := by exact hpos
  have htneg : 0 < -t (k.val+1) := by
    have he : Fin.ofNat (n+3) (k.val+1)=k+1 := by rw [ofNat_succ_eq]; simp
    change 0 < -s (Fin.ofNat (n+3) (k.val+1))
    rw [he]; linarith
  have hp_arc (j : Fin (n+3)) (hj₁ : 0<j) (hj₂ : j<k) : 0<s j := by
    change 0<j.val at hj₁
    change j.val<k.val at hj₂
    have hnz (b : ℕ) (hb₁ : 1≤b) (hb₂ : b≤1+(j.val-1)) : t b≠0 := by
      have hb : b<n+3 := by have := j.isLt; omega
      intro he
      have hcases := (hzero (Fin.ofNat (n+3) b)).mp he
      rcases hcases with hz|hz
      · have hv := congrArg Fin.val hz
        change b%(n+3)=0 at hv
        rw [Nat.mod_eq_of_lt hb] at hv; omega
      · have hv := congrArg Fin.val hz
        change b%(n+3)=k.val at hv
        rw [Nat.mod_eq_of_lt hb] at hv; omega
    have hc (b : ℕ) : ¬(0<t b ∧ t (b+1)<0) := by
      simpa only [t,ofNat_succ_eq] using hcross (Fin.ofNat (n+3) b)
    have h := sign_interval t 1 (j.val-1) htpos hnz hc
    rw [show 1+(j.val-1)=j.val by omega] at h
    simpa [t] using h
  have hn_arc (j : Fin (n+3)) (hj : k<j) : s j<0 := by
    change k.val<j.val at hj
    have hnz (b : ℕ) (hb₁ : k.val+1≤b) (hb₂ : b≤k.val+1+(j.val-(k.val+1))) : -t b≠0 := by
      have hb : b<n+3 := by have := j.isLt; omega
      intro he
      have hcases := (hzero (Fin.ofNat (n+3) b)).mp (neg_eq_zero.mp he)
      rcases hcases with hz|hz
      · have hv := congrArg Fin.val hz
        change b%(n+3)=0 at hv
        rw [Nat.mod_eq_of_lt hb] at hv; omega
      · have hv := congrArg Fin.val hz
        change b%(n+3)=k.val at hv
        rw [Nat.mod_eq_of_lt hb] at hv; omega
    have hc (b : ℕ) : ¬(0< -t b ∧ -t (b+1)<0) := by
      intro h
      apply hcross' (Fin.ofNat (n+3) b)
      simp only [t,ofNat_succ_eq] at h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have h := sign_interval (fun b => -t b) (k.val+1) (j.val-(k.val+1)) htneg hnz hc
    rw [show k.val+1+(j.val-(k.val+1))=j.val by omega] at h
    simpa [t] using h
  intro j
  change (0<s j ↔ 0<j ∧ j<k) ∧ (s j<0 ↔ k<j)
  constructor
  · refine ⟨?_,fun hj=>hp_arc j hj.1 hj.2⟩
    intro hj
    have hne₀ : j≠0 := fun h => (ne_of_gt hj) ((hzero j).mpr (Or.inl h))
    have hne₁ : j≠k := fun h => (ne_of_gt hj) ((hzero j).mpr (Or.inr h))
    refine ⟨Fin.pos_iff_ne_zero.mpr hne₀,?_⟩
    rcases lt_or_gt_of_ne hne₁ with h|h
    · exact h
    · linarith [hn_arc j h]
  · refine ⟨?_,hn_arc j⟩
    intro hj
    have hne₀ : j≠0 := fun h => (ne_of_lt hj) ((hzero j).mpr (Or.inl h))
    have hne₁ : j≠k := fun h => (ne_of_lt hj) ((hzero j).mpr (Or.inr h))
    rcases lt_or_gt_of_ne hne₁ with h|h
    · linarith [hp_arc j (Fin.pos_iff_ne_zero.mpr hne₀) h]
    · exact h

#print axioms sign_interval
#print axioms signed_arcs


/-- Each parallel partner reverses the sign of every nonparallel
normal increment. The positive and negative arcs therefore have equal
cardinality. The unique partner is exactly halfway around the cycle. -/
theorem opposite_offset (v : Fin (n+3) → P) (hs : strictSides v)
    (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (hpair : ∀ i, ∃! j, i≠j ∧ Parallel v i j)
    (i k : Fin (n+3)) (hk : k≠0) (hp : Parallel v i (i+k)) :
    2*k.val=n+3 := by
  classical
  let f : Fin (n+3) → Fin (n+3) := fun i => Classical.choose (hpair i).exists
  have hf (j : Fin (n+3)) : j≠f j ∧ Parallel v j (f j) := Classical.choose_spec (hpair j).exists
  have huni (j l : Fin (n+3)) (hl : j≠l ∧ Parallel v j l) : l=f j := by
    by_contra h
    exact no_three_parallel v hs hedge j l (f j) hl.1 (hf j).1 h hl.2 (hf j).2
  have hinv : Function.Involutive f := by
    intro j
    exact (huni (f j) j ⟨(hf j).1.symm,parallel_symm v _ _ (hf j).2⟩).symm
  let g (j : Fin (n+3)) := f (i+j)-i
  have hg (j : Fin (n+3)) : i+g j=f (i+j) := by unfold g; abel
  have hginv : Function.Involutive g := by
    intro j
    unfold g
    change f (i+g j)-i=j
    rw [hg,hinv]; abel
  let s (j : Fin (n+3)) := det2 (edgeVector v i) (edgeVector v (i+j))
  have hsign (j : Fin (n+3)) : ∃ r : ℝ, r<0 ∧ s (g j)=r*s j := by
    obtain ⟨r,hr,he⟩ := parallel_negative v hs hedge (i+j) (f (i+j)) (hf _).1 (hf _).2
    refine ⟨r,hr,?_⟩
    unfold s; rw [hg,he]; unfold det2; simp [smul_eq_mul]; ring
  let A := Finset.univ.filter (fun j : Fin (n+3) => 0 < s j)
  let B := Finset.univ.filter (fun j : Fin (n+3) => s j < 0)
  have hImage : A.image g=B := by
    ext j
    constructor
    · intro hj
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨r,hr,he⟩ := hsign l
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [he]; exact mul_neg_of_neg_of_pos hr (Finset.mem_filter.mp hl).2⟩
    · intro hj
      refine Finset.mem_image.mpr ⟨g j,?_,hginv j⟩
      obtain ⟨r,hr,he⟩ := hsign j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [he]; exact mul_pos_of_neg_of_neg hr (Finset.mem_filter.mp hj).2⟩
  have hcard : A.card=B.card := by rw [← hImage,Finset.card_image_of_injective _ hginv.injective]
  have heA : A=Finset.Ioo 0 k := by
    ext j; simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioo]
    exact (signed_arcs v hs hedge i k hk hp j).1
  have heB : B=Finset.Ioi k := by
    ext j; simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioi]
    exact (signed_arcs v hs hedge i k hk hp j).2
  rw [heA,heB,Fin.card_Ioo,Fin.card_Ioi] at hcard
  have hkp : 0<k.val := by
    exact Fin.pos_iff_ne_zero.mpr hk
  have hkl := k.isLt
  change k.val-0-1=n+3-1-k.val at hcard
  omega

theorem strict_polygon_cyclic_partner (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hs : strictSides v) (hedge : ∀ i, edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) :
    ∀ i, Parallel v i (i+Fin.ofNat (n+3) ((n+3)/2)) := by
  have hedge' : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)) := hC ▸ hedge
  have hpair := (strict_polygon_even v C hC hc hint hs hedge hconst).2
  intro i
  obtain ⟨j,hj,_⟩ := hpair i
  let k := j-i
  have hk : k≠0 := by intro he; exact hj.1 (sub_eq_zero.mp he).symm
  have he : i+k=j := by unfold k; abel
  have hp : Parallel v i (i+k) := he.symm ▸ hj.2
  have hmid := opposite_offset v hs hedge' hpair i k hk hp
  have he' : k=Fin.ofNat (n+3) ((n+3)/2) := by
    apply Fin.ext
    change k.val=((n+3)/2)%(n+3)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rwa [← he']

/-- The common midpoint from reversed equal edges reflects the entire
original hull, not merely the list of vertices. -/
theorem opposite_displacement_hull {m : ℕ} [NeZero m] (v : Fin m → P) (s : Fin m)
    (C : Set P) (hC : C=convexHull ℝ (Set.range v))
    (h : ∀ i, v (i+s+1)-v (i+s)= -(v (i+1)-v i)) :
    (mirror (mid (v 0) (v s))) '' C=C := by
  let c := mid (v 0) (v s)
  have hm : (2:ℝ) • c=v 0+v s := by unfold c mid; module
  have hreflection (i : Fin m) : mirror c (v i)=v (i+s) := by
    change (2:ℝ) • c-v i=_
    rw [hm,← opposite_displacement_center v s h i]
    abel
  change mirror c '' C=C
  rw [hC,AffineMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨x,⟨i,rfl⟩,rfl⟩
    rw [hreflection]
    exact ⟨i+s,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨v (i-s),⟨i-s,rfl⟩,?_⟩
    rw [hreflection,sub_add_cancel]

#print axioms opposite_displacement_hull
#print axioms opposite_offset
#print axioms strict_polygon_cyclic_partner

end PolygonCyclicPairing
