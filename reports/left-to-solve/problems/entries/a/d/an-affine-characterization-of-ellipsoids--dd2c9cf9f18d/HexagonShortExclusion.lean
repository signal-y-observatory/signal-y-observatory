import HexagonOppositePairs
import HexagonShortCertificateSplit

open Set MeasureTheory
open scoped ENNReal
namespace HexagonShortExclusion
open ReflectedAreaConvexity QuadrilateralEdgeStrip PentagonPairRestriction HexagonOppositePairs SharedEdgeVertexPair
open HexagonShortCertificate

/-- Signed original determinant coordinates based at the actual first
vertex, not independent numerical substitutes. -/
noncomputable def coordinates (s : ℝ) (v : Fin 6 → P) : Fin 10 → ℝ :=
  fun j => s * (match j.val with
  | 0 => tri (v 0) (v 1) (v 2)
  | 1 => tri (v 0) (v 1) (v 3)
  | 2 => tri (v 0) (v 1) (v 4)
  | 3 => tri (v 0) (v 1) (v 5)
  | 4 => tri (v 0) (v 2) (v 3)
  | 5 => tri (v 0) (v 2) (v 4)
  | 6 => tri (v 0) (v 2) (v 5)
  | 7 => tri (v 0) (v 3) (v 4)
  | 8 => tri (v 0) (v 3) (v 5)
  | _ => tri (v 0) (v 4) (v 5))

theorem edgeDet_original (s : ℝ) (v : Fin 6 → P) (i j : Fin 6) :
    edgeDet (coordinates s v) i j=s*tri (v 0) (v i) (v j) := by
  fin_cases i <;> fin_cases j
  · change 0=s*tri (v 0) (v 0) (v 0)
    unfold tri det2
    simp
  · change 0=s*tri (v 0) (v 0) (v 1)
    unfold tri det2
    simp
  · change 0=s*tri (v 0) (v 0) (v 2)
    unfold tri det2
    simp
  · change 0=s*tri (v 0) (v 0) (v 3)
    unfold tri det2
    simp
  · change 0=s*tri (v 0) (v 0) (v 4)
    unfold tri det2
    simp
  · change 0=s*tri (v 0) (v 0) (v 5)
    unfold tri det2
    simp
  · change 0=s*tri (v 0) (v 1) (v 0)
    unfold tri det2
    simp
  · change 0=s*tri (v 0) (v 1) (v 1)
    unfold tri det2
    simp [mul_comm]
  · change s*tri (v 0) (v 1) (v 2)=s*tri (v 0) (v 1) (v 2)
    rfl
  · change s*tri (v 0) (v 1) (v 3)=s*tri (v 0) (v 1) (v 3)
    rfl
  · change s*tri (v 0) (v 1) (v 4)=s*tri (v 0) (v 1) (v 4)
    rfl
  · change s*tri (v 0) (v 1) (v 5)=s*tri (v 0) (v 1) (v 5)
    rfl
  · change 0=s*tri (v 0) (v 2) (v 0)
    unfold tri det2
    simp
  · change -(s*tri (v 0) (v 1) (v 2))=s*tri (v 0) (v 2) (v 1)
    unfold tri det2
    simp; ring
  · change 0=s*tri (v 0) (v 2) (v 2)
    unfold tri det2
    simp [mul_comm]
  · change s*tri (v 0) (v 2) (v 3)=s*tri (v 0) (v 2) (v 3)
    rfl
  · change s*tri (v 0) (v 2) (v 4)=s*tri (v 0) (v 2) (v 4)
    rfl
  · change s*tri (v 0) (v 2) (v 5)=s*tri (v 0) (v 2) (v 5)
    rfl
  · change 0=s*tri (v 0) (v 3) (v 0)
    unfold tri det2
    simp
  · change -(s*tri (v 0) (v 1) (v 3))=s*tri (v 0) (v 3) (v 1)
    unfold tri det2
    simp; ring
  · change -(s*tri (v 0) (v 2) (v 3))=s*tri (v 0) (v 3) (v 2)
    unfold tri det2
    simp; ring
  · change 0=s*tri (v 0) (v 3) (v 3)
    unfold tri det2
    simp [mul_comm]
  · change s*tri (v 0) (v 3) (v 4)=s*tri (v 0) (v 3) (v 4)
    rfl
  · change s*tri (v 0) (v 3) (v 5)=s*tri (v 0) (v 3) (v 5)
    rfl
  · change 0=s*tri (v 0) (v 4) (v 0)
    unfold tri det2
    simp
  · change -(s*tri (v 0) (v 1) (v 4))=s*tri (v 0) (v 4) (v 1)
    unfold tri det2
    simp; ring
  · change -(s*tri (v 0) (v 2) (v 4))=s*tri (v 0) (v 4) (v 2)
    unfold tri det2
    simp; ring
  · change -(s*tri (v 0) (v 3) (v 4))=s*tri (v 0) (v 4) (v 3)
    unfold tri det2
    simp; ring
  · change 0=s*tri (v 0) (v 4) (v 4)
    unfold tri det2
    simp [mul_comm]
  · change s*tri (v 0) (v 4) (v 5)=s*tri (v 0) (v 4) (v 5)
    rfl
  · change 0=s*tri (v 0) (v 5) (v 0)
    unfold tri det2
    simp
  · change -(s*tri (v 0) (v 1) (v 5))=s*tri (v 0) (v 5) (v 1)
    unfold tri det2
    simp; ring
  · change -(s*tri (v 0) (v 2) (v 5))=s*tri (v 0) (v 5) (v 2)
    unfold tri det2
    simp; ring
  · change -(s*tri (v 0) (v 3) (v 5))=s*tri (v 0) (v 5) (v 3)
    unfold tri det2
    simp; ring
  · change -(s*tri (v 0) (v 4) (v 5))=s*tri (v 0) (v 5) (v 4)
    unfold tri det2
    simp; ring
  · change 0=s*tri (v 0) (v 5) (v 5)
    unfold tri det2
    simp [mul_comm]

theorem areaCoord_original (s : ℝ) (v : Fin 6 → P) (i j k : Fin 6) :
    areaCoord (coordinates s v) i j k=s*tri (v i) (v j) (v k) := by
  unfold areaCoord
  rw [edgeDet_original,edgeDet_original,edgeDet_original]
  unfold tri det2
  simp
  ring

theorem coordinates_rank_two (s : ℝ) (v : Fin 6 → P) :
    plucker0 (coordinates s v)=0 ∧ plucker1 (coordinates s v)=0 ∧
    plucker2 (coordinates s v)=0 ∧ plucker3 (coordinates s v)=0 ∧
    plucker4 (coordinates s v)=0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    norm_num [plucker0,plucker1,plucker2,plucker3,plucker4,coordinates,tri,det2] <;> ring

/-- The exact original gate is the signed pair of linear inequalities
in triangle determinants. -/
theorem gate_tri_sum (p q x z : P) :
    HexagonOppositePairs.gate p q x z ↔ |tri x z p+tri x z q|≤|tri x p q| := by
  have he : det2 (centered p q x) (centered p q z)=2*(tri x z p+tri x z q) := by
    unfold centered tri det2
    simp [smul_eq_mul]
    ring
  unfold HexagonOppositePairs.gate
  rw [he,centered_side,abs_mul,abs_mul]
  norm_num

abbrev Cyclic (i j k : Fin 6) : Prop := (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)

theorem sorted_to_cyclic (s : ℝ) (v : Fin 6 → P)
    (h : ∀ i j k : Fin 6, i<j → j<k → 0<s*tri (v i) (v j) (v k)) :
    ∀ i j k : Fin 6, Cyclic i j k→0<s*tri (v i) (v j) (v k) := by
  intro i j k hc
  rcases hc with ⟨hij,hjk⟩|⟨hjk,hki⟩|⟨hki,hij⟩
  · exact h i j k hij hjk
  · rw [tri_cyclic]; exact h j k i hjk hki
  · rw [← tri_cyclic (v k) (v i) (v j)]; exact h k i j hki hij

/-- An anchor pair test in the original body, independent of chart
choice or orientation of the coordinate axes. -/
def AbsEdge (v : Fin 6 → P) (i p q : Fin 6) : Prop :=
  ∀ z : Fin 6, HexagonOppositePairs.gate (v p) (v q) (v i) (v z) ∧
    HexagonOppositePairs.gate (v p) (v q) (v (i+1)) (v z)

def AbsChoice (v : Fin 6 → P) (i : Fin 6) : Prop :=
  AbsEdge v i (i+2) (i+4) ∨ AbsEdge v i (i+2) (i+5) ∨ AbsEdge v i (i+3) (i+5)

theorem pairOnEdge_abs (v : Fin 6 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (i p q : Fin 6)
    (h : pairOnEdge C (v i) (v (i+1)) (v p) (v q)) :
    AbsEdge v i p q := by
  intro z
  exact pairOnEdge_gate C _ _ _ _ h _ (hC.symm ▸ subset_convexHull ℝ _ ⟨z,rfl⟩)

theorem absEdge_to_gate (s : ℝ) (v : Fin 6 → P) (i p q : Fin 6)
    (hs : s=1 ∨ s= -1)
    (hpos : ∀ a, a=i ∨ a=i+1 → 0<s*tri (v a) (v p) (v q))
    (h : AbsEdge v i p q) : Gate (coordinates s v) i p q := by
  intro a ha z
  have hg : HexagonOppositePairs.gate (v p) (v q) (v a) (v z) := by
    rcases ha with rfl|rfl
    · exact (h z).1
    · exact (h z).2
  have hh := (gate_tri_sum _ _ _ _).mp hg
  have hsig : |s|=1 := by rcases hs with rfl|rfl <;> norm_num
  have hab : |s*(tri (v a) (v z) (v p)+tri (v a) (v z) (v q))| ≤
      |s*tri (v a) (v p) (v q)| := by rw [abs_mul,abs_mul,hsig,one_mul,one_mul]; exact hh
  rw [abs_of_pos (hpos a ha)] at hab
  have hh' := abs_le.mp hab
  simp only [areaCoord_original]
  constructor <;> linarith [hh'.1,hh'.2]

theorem cyclic_offsets (i a : Fin 6) (ha : a=i ∨ a=i+1) :
    Cyclic a (i+2) (i+4) ∧ Cyclic a (i+2) (i+5) ∧ Cyclic a (i+3) (i+5) := by
  have h : ∀ i a : Fin 6, a=i ∨ a=i+1 →
      Cyclic a (i+2) (i+4) ∧ Cyclic a (i+2) (i+5) ∧ Cyclic a (i+3) (i+5) := by decide
  exact h i a ha

theorem absChoice_to_choice (s : ℝ) (v : Fin 6 → P) (i : Fin 6)
    (hs : s=1 ∨ s= -1) (hpos : ∀ a p q, Cyclic a p q→0<s*tri (v a) (v p) (v q))
    (h : AbsChoice v i) : Choice (coordinates s v) i := by
  rcases h with h|h|h
  · exact Or.inl (absEdge_to_gate s v i _ _ hs (fun a ha => hpos _ _ _ (cyclic_offsets i a ha).1) h)
  · exact Or.inr (Or.inl (absEdge_to_gate s v i _ _ hs (fun a ha => hpos _ _ _ (cyclic_offsets i a ha).2.1) h))
  · exact Or.inr (Or.inr (absEdge_to_gate s v i _ _ hs (fun a ha => hpos _ _ _ (cyclic_offsets i a ha).2.2) h))

theorem short_first_original_impossible (s : ℝ) (v : Fin 6 → P)
    (hs : s=1 ∨ s= -1)
    (hpos : ∀ i j k : Fin 6, i<j→j<k→0<s*tri (v i) (v j) (v k))
    (h0 : AbsEdge v 0 2 4) (h1 : AbsChoice v 1) (h2 : AbsChoice v 2) (h3 : AbsChoice v 3) : False := by
  have hc := sorted_to_cyclic s v hpos
  have hG0 : Gate (coordinates s v) 0 2 4 :=
    absEdge_to_gate s v 0 2 4 hs (fun a ha => hc a 2 4 (cyclic_offsets 0 a ha).1) h0
  obtain ⟨p0,p1,p2,p3,p4⟩ := coordinates_rank_two s v
  exact short_first_impossible (coordinates s v)
    (fun i j k hij hjk => by rw [areaCoord_original]; exact hpos i j k hij hjk)
    p0 p1 p2 p3 p4 hG0
    (absChoice_to_choice s v 1 hs hc h1) (absChoice_to_choice s v 2 hs hc h2)
    (absChoice_to_choice s v 3 hs hc h3)

theorem absEdge_rotate (v : Fin 6 → P) (k i p q : Fin 6)
    (h : AbsEdge v (k+i) (k+p) (k+q)) :
    AbsEdge (fun j => v (k+j)) i p q := by
  intro z
  simpa only [add_assoc] using h (k+z)

theorem absChoice_rotate (v : Fin 6 → P) (k i : Fin 6)
    (h : AbsChoice v (k+i)) : AbsChoice (fun j => v (k+j)) i := by
  rcases h with h|h|h
  · exact Or.inl (absEdge_rotate v k i _ _ (by simpa only [add_assoc] using h))
  · exact Or.inr (Or.inl (absEdge_rotate v k i _ _ (by simpa only [add_assoc] using h)))
  · exact Or.inr (Or.inr (absEdge_rotate v k i _ _ (by simpa only [add_assoc] using h)))

theorem reverse_index_arithmetic (k i : Fin 6) :
    k+1-i=(k-i)+1 ∧ k+1-(i+1)=k-i ∧
    k+1-(i+2)=(k-i)+5 ∧ k+1-(i+3)=(k-i)+4 ∧
    k+1-(i+4)=(k-i)+3 ∧ k+1-(i+5)=(k-i)+2 := by
  have h : ∀ k i : Fin 6, k+1-i=(k-i)+1 ∧ k+1-(i+1)=k-i ∧
      k+1-(i+2)=(k-i)+5 ∧ k+1-(i+3)=(k-i)+4 ∧
      k+1-(i+4)=(k-i)+3 ∧ k+1-(i+5)=(k-i)+2 := by decide
  exact h k i

theorem absEdge_reverse (v : Fin 6 → P) (k i p q : Fin 6)
    (h : AbsEdge v (k-i) (k+1-q) (k+1-p)) :
    AbsEdge (fun j => v (k+1-j)) i p q := by
  intro z
  have hh := h (k+1-z)
  have ha := reverse_index_arithmetic k i
  constructor
  · change HexagonOppositePairs.gate (v (k+1-p)) (v (k+1-q)) (v (k+1-i)) (v (k+1-z))
    rw [ha.1]
    exact (gate_swap_pair _ _ _ _).mp hh.2
  · change HexagonOppositePairs.gate (v (k+1-p)) (v (k+1-q)) (v (k+1-(i+1))) (v (k+1-z))
    rw [ha.2.1]
    exact (gate_swap_pair _ _ _ _).mp hh.1

theorem absChoice_reverse (v : Fin 6 → P) (k i : Fin 6)
    (h : AbsChoice v (k-i)) : AbsChoice (fun j => v (k+1-j)) i := by
  have ha := reverse_index_arithmetic k i
  rcases h with h|h|h
  · exact Or.inr (Or.inr (absEdge_reverse v k i _ _ (by rw [ha.2.2.2.2.2,ha.2.2.2.1]; exact h)))
  · exact Or.inr (Or.inl (absEdge_reverse v k i _ _ (by rw [ha.2.2.2.2.2,ha.2.2.1]; exact h)))
  · exact Or.inl (absEdge_reverse v k i _ _ (by rw [ha.2.2.2.2.1,ha.2.2.1]; exact h))

/-- The exact four-edge certificate applies at every original starting
vertex and to both short orientations by cyclic rotation or reversal. -/
theorem hexagon_short_pairs_impossible (v : Fin 6 → P)
    (hpos : ∀ i j k : Fin 6, i<j→j<k→0<tri (v i) (v j) (v k))
    (h : ∀ i, AbsChoice v i) :
    ∀ i, ¬ AbsEdge v i (i+2) (i+4) ∧ ¬ AbsEdge v i (i+3) (i+5) := by
  have hc := sorted_to_cyclic 1 v (fun i j k hij hjk => by simpa using hpos i j k hij hjk)
  intro k
  constructor
  · intro hs
    let w : Fin 6 → P := fun j => v (k+j)
    have hw : ∀ i j l : Fin 6, i<j→j<l→0<(1:ℝ)*tri (w i) (w j) (w l) := by
      intro i j l hij hjl
      have hh : ∀ k i j l : Fin 6, i<j→j<l→Cyclic (k+i) (k+j) (k+l) := by decide
      exact hc _ _ _ (hh k i j l hij hjl)
    have h0 : AbsEdge w 0 2 4 := absEdge_rotate v k 0 2 4 (by simpa using hs)
    exact short_first_original_impossible 1 w (Or.inl rfl) hw h0
      (absChoice_rotate v k 1 (h (k+1))) (absChoice_rotate v k 2 (h (k+2)))
      (absChoice_rotate v k 3 (h (k+3)))
  · intro hs
    let w : Fin 6 → P := fun j => v (k+1-j)
    have hw : ∀ i j l : Fin 6, i<j→j<l→0<(-1:ℝ)*tri (w i) (w j) (w l) := by
      intro i j l hij hjl
      have hh : ∀ k i j l : Fin 6, i<j→j<l→Cyclic (k+1-j) (k+1-i) (k+1-l) := by decide
      have hp := hc _ _ _ (hh k i j l hij hjl)
      change 0<(-1:ℝ)*tri (v (k+1-i)) (v (k+1-j)) (v (k+1-l))
      rw [tri_swap_first]
      linarith
    have h0 : AbsEdge w 0 2 4 := by
      apply absEdge_reverse v k 0 2 4
      have ha := reverse_index_arithmetic k 0
      simp only [zero_add,sub_zero] at ha ⊢
      rw [ha.2.2.2.2.1,ha.2.2.1]
      simpa using hs
    exact short_first_original_impossible (-1) w (Or.inr rfl) hw h0
      (absChoice_reverse v k 1 (h (k-1))) (absChoice_reverse v k 2 (h (k-2)))
      (absChoice_reverse v k 3 (h (k-3)))

def PairChoice (C : Set P) (v : Fin 6 → P) (i : Fin 6) : Prop :=
  pairOnEdge C (v i) (v (i+1)) (v (i+2)) (v (i+4)) ∨
  pairOnEdge C (v i) (v (i+1)) (v (i+2)) (v (i+5)) ∨
  pairOnEdge C (v i) (v (i+1)) (v (i+3)) (v (i+5))

theorem hexagon_pair_choices_symmetric (v : Fin 6 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v))
    (hpos : ∀ i j k : Fin 6, i<j→j<k→0<tri (v i) (v j) (v k))
    (h : ∀ i, PairChoice C v i) :
    (mirror (mid (v 0) (v 3))) '' C=C := by
  have ha (i : Fin 6) : AbsChoice v i := by
    rcases h i with h₁|h₂|h₃
    · exact Or.inl (pairOnEdge_abs v C hC _ _ _ h₁)
    · exact Or.inr (Or.inl (pairOnEdge_abs v C hC _ _ _ h₂))
    · exact Or.inr (Or.inr (pairOnEdge_abs v C hC _ _ _ h₃))
  have hn := hexagon_short_pairs_impossible v hpos ha
  have hOpp (i : Fin 6) : pairOnEdge C (v i) (v (i+1)) (v (i+2)) (v (i+5)) := by
    rcases h i with h₁|h₂|h₃
    · exact ((hn i).1 (pairOnEdge_abs v C hC _ _ _ h₁)).elim
    · exact h₂
    · exact ((hn i).2 (pairOnEdge_abs v C hC _ _ _ h₃)).elim
  exact cyclic_opposite_arrangement_symmetric v C hC hpos (hOpp 0) (hOpp 1) (hOpp 2)
    (hOpp 3) (hOpp 4) (hOpp 5)

/-- A zero-height face is recovered from the actual generators; a
positive-height generator cannot create a new zero-height point. -/
theorem zero_face_generators (V : Set P)
    (hV : ∀ p∈V, 0≤p.1 ∧ (p.1=0→0≤p.2 ∧ p.2≤1)) :
    ∀ p∈convexHull ℝ V, p.1=0→0≤p.2 ∧ p.2≤1 := by
  let S : Set P := {p | 0≤p.1 ∧ (p.1=0 → 0≤p.2 ∧ p.2≤1)}
  have hs : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change 0≤x.1 ∧ (x.1=0 → 0≤x.2 ∧ x.2≤1) at hx
    change 0≤y.1 ∧ (y.1=0 → 0≤y.2 ∧ y.2≤1) at hy
    change 0≤a*x.1+b*y.1 ∧ (a*x.1+b*y.1=0 → 0≤a*x.2+b*y.2 ∧ a*x.2+b*y.2≤1)
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_⟩
    intro hzero
    have hx₀ : a*x.1=0 := by nlinarith [mul_nonneg hb hy.1]
    have hy₀ : b*y.1=0 := by nlinarith [mul_nonneg ha hx.1]
    have hxb : 0≤a*x.2 ∧ a*x.2≤a := by
      rcases mul_eq_zero.mp hx₀ with h|h
      · simp [h]
      · exact ⟨mul_nonneg ha (hx.2 h).1,by simpa using mul_le_mul_of_nonneg_left (hx.2 h).2 ha⟩
    have hyb : 0≤b*y.2 ∧ b*y.2≤b := by
      rcases mul_eq_zero.mp hy₀ with h|h
      · simp [h]
      · exact ⟨mul_nonneg hb (hy.2 h).1,by simpa using mul_le_mul_of_nonneg_left (hy.2 h).2 hb⟩
    exact ⟨by linarith [hxb.1,hyb.1],by linarith [hxb.2,hyb.2]⟩
  exact fun p hp => (convexHull_min hV hs hp).2

theorem cyclic_hex_vertex_set (v : Fin 6 → P) (i : Fin 6) :
    Set.range v=({v i,v (i+1),v (i+2),v (i+3),v (i+4),v (i+5)}:Set P) := by
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    have h : ∀ i j : Fin 6, j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 ∨ j=i+5 := by decide
    rcases h i j with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · intro hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨i,rfl⟩
    · exact ⟨i+1,rfl⟩
    · exact ⟨i+2,rfl⟩
    · exact ⟨i+3,rfl⟩
    · exact ⟨i+4,rfl⟩
    · exact ⟨i+5,rfl⟩

/-- Every edge of the original strictly convex cyclic hexagon has one
of the three recovered pair choices. -/
theorem constant_hexagon_choices (v : Fin 6 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v))
    (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hpos : ∀ i j k : Fin 6, i<j→j<k→0<tri (v i) (v j) (v k))
    (hedge : ∀ i, edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) : ∀ i, PairChoice C v i := by
  have hcyc := sorted_to_cyclic 1 v (fun i j k h₁ h₂ => by simpa using hpos i j k h₁ h₂)
  have hrot : ∀ i j k l : Fin 6, j<k→k<l→Cyclic (i+j) (i+k) (i+l) := by decide
  intro i
  let a := v i
  let b := v (i+1)
  let c := v (i+2)
  let d := v (i+3)
  let e := v (i+4)
  let f := v (i+5)
  obtain ⟨g,hga,hgb,hside⟩ := edge_chart C a b (hedge i)
  let C' := g '' C
  let c' := g c
  let d' := g d
  let e' := g e
  let f' := g f
  have hC' : C'=convexHull ℝ ({(0,0),(0,1),c',d',e',f'}:Set P) := by
    change g.toAffineMap '' C=_
    rw [hC,AffineMap.image_convexHull,cyclic_hex_vertex_set v i]
    change convexHull ℝ (g '' ({a,b,c,d,e,f}:Set P))=_
    simp [image_insert_eq,image_singleton,hga,hgb,c',d',e',f']
  have hc' : IsCompact C' := hc.image (affine_continuous g)
  have hint' : (interior C').Nonempty := by
    change (interior ((affineHomeo g) '' C)).Nonempty
    rw [← (affineHomeo g).image_interior]
    exact hint.image _
  have hs' : ∀ z∈C',0≤z.1 := by rintro _ ⟨z,hz,rfl⟩; exact hside z hz
  have hv (j : Fin 6) : v j∈C := hC.symm ▸ subset_convexHull ℝ _ ⟨j,rfl⟩
  have hsign : triFactor g<0 := by
    have hh := tri_affine g a b c
    rw [hga,hgb] at hh
    have hz : -(g c).1=triFactor g*tri a b c := by simpa [tri,det2] using hh
    have hh' : 0<tri a b c := by
      have h := hcyc _ _ _ (hrot i 0 1 2 (by decide) (by decide))
      simpa [a,b,c] using h
    have hn : triFactor g*tri a b c≤0 := by rw [← hz]; linarith [hside c (hv (i+2))]
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_left hn hh') (triFactor_ne_zero g)
  have hheight (j : Fin 6) (hj : 1<j) : 0<(g (v (i+j))).1 := by
    have hh := tri_affine g a b (v (i+j))
    rw [hga,hgb] at hh
    have hz : -(g (v (i+j))).1=triFactor g*tri a b (v (i+j)) := by simpa [tri,det2] using hh
    have hh' : 0<tri a b (v (i+j)) := by
      have h := hcyc _ _ _ (hrot i 0 1 j (by decide) hj)
      simpa [a,b] using h
    linarith [mul_neg_of_neg_of_pos hsign hh']
  have hcpos : 0<c'.1 := hheight 2 (by decide)
  have hdpos : 0<d'.1 := hheight 3 (by decide)
  have hepos : 0<e'.1 := hheight 4 (by decide)
  have hfpos : 0<f'.1 := hheight 5 (by decide)
  have hzero : ∀ z∈C', z.1=0→0≤z.2 ∧ z.2≤1 := by
    rw [hC']
    apply zero_face_generators
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact ⟨hcpos.le,fun hh => (ne_of_gt hcpos hh).elim⟩
    · exact ⟨hdpos.le,fun hh => (ne_of_gt hdpos hh).elim⟩
    · exact ⟨hepos.le,fun hh => (ne_of_gt hepos hh).elim⟩
    · exact ⟨hfpos.le,fun hh => (ne_of_gt hfpos hh).elim⟩
  have hcd : edgeSide C c d := by simpa [c,d,add_assoc,show (2:Fin 6)+1=3 by decide] using hedge (i+2)
  have hde : edgeSide C d e := by simpa [d,e,add_assoc,show (3:Fin 6)+1=4 by decide] using hedge (i+3)
  have hef : edgeSide C e f := by simpa [e,f,add_assoc,show (4:Fin 6)+1=5 by decide] using hedge (i+4)
  have hord (j k : Fin 6) (hj : 0<j) (hjk : j<k) :
      0≤upperNumerator 0 (g (v (i+j))) (g (v (i+k))) := by
    have hh := tri_affine g a (v (i+j)) (v (i+k))
    rw [hga] at hh
    have hzero : -upperNumerator 0 (g (v (i+j))) (g (v (i+k))) =
        triFactor g*tri a (v (i+j)) (v (i+k)) := by
      rw [← hh]
      unfold upperNumerator tri det2
      simp
      ring
    have hh' : 0<tri a (v (i+j)) (v (i+k)) := by
      have h := hcyc _ _ _ (hrot i 0 j k hj hjk)
      simpa [a] using h
    linarith [mul_neg_of_neg_of_pos hsign hh']
  have hpair := hexagon_three_ordered_candidates C' c' d' e' f' hC' hc' hint'
    (constantBoundary_image C g hconst) hs' hzero hcpos hdpos hepos hfpos
    (edgeSide_image C g c d hcd) (edgeSide_image C g d e hde) (edgeSide_image C g e f hef)
    (hord 2 4 (by decide) (by decide)) (hord 2 5 (by decide) (by decide)) (hord 3 5 (by decide) (by decide))
  rcases hpair with h₁|h₂|h₃
  · exact Or.inl ⟨g,hga,hgb,h₁⟩
  · exact Or.inr (Or.inl ⟨g,hga,hgb,h₂⟩)
  · exact Or.inr (Or.inr ⟨g,hga,hgb,h₃⟩)

/-- The complete strictly convex hexagon case: no short pair survives,
and all opposite pairs force one common center of the original hull. -/
theorem strict_hexagon_constant_symmetric (v : Fin 6 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v))
    (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hpos : ∀ i j k : Fin 6, i<j→j<k→0<tri (v i) (v j) (v k))
    (hedge : ∀ i, edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) :
    (mirror (mid (v 0) (v 3))) '' C=C :=
  hexagon_pair_choices_symmetric v C hC hpos (constant_hexagon_choices v C hC hc hint hpos hedge hconst)

#print axioms edgeDet_original
#print axioms areaCoord_original
#print axioms coordinates_rank_two
#print axioms gate_tri_sum
#print axioms sorted_to_cyclic
#print axioms pairOnEdge_abs
#print axioms absEdge_to_gate
#print axioms cyclic_offsets
#print axioms absChoice_to_choice
#print axioms short_first_original_impossible
#print axioms absEdge_rotate
#print axioms absChoice_rotate
#print axioms absEdge_reverse
#print axioms absChoice_reverse
#print axioms hexagon_short_pairs_impossible
#print axioms hexagon_pair_choices_symmetric
#print axioms zero_face_generators
#print axioms cyclic_hex_vertex_set
#print axioms constant_hexagon_choices
#print axioms strict_hexagon_constant_symmetric
end HexagonShortExclusion
