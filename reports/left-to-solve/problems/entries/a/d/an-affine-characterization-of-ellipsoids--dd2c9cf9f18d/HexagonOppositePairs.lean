import PentagonPairRestriction

open Set MeasureTheory
open scoped ENNReal
namespace HexagonOppositePairs
open ReflectedAreaConvexity SharedEdgeVertexPair QuadrilateralEdgeStrip PentagonPairRestriction

/-- Twice the displacement from the original pair midpoint. -/
def centered (p q x : P) : P := (2:ℝ) • x-p-q

/-- Coordinate-free form of the actual common support-reading test. -/
def gate (p q x z : P) : Prop :=
  |det2 (centered p q x) (centered p q z)| ≤
    |det2 (centered p q x) (p-q)|

theorem gate_swap_pair (p q x z : P) : gate p q x z ↔ gate q p x z := by
  unfold gate centered
  rw [show (2:ℝ) • x-p-q=(2:ℝ) • x-q-p by abel,
      show (2:ℝ) • z-p-q=(2:ℝ) • z-q-p by abel,
      show q-p= -(p-q) by abel]
  have he : det2 ((2:ℝ) • x-q-p) (-(p-q)) = -det2 ((2:ℝ) • x-q-p) (p-q) := by
    unfold det2; simp; ring
  rw [he,abs_neg]

theorem centered_side (p q x : P) :
    det2 (centered p q x) (p-q)=2*tri x p q := by
  unfold centered tri det2
  simp [smul_eq_mul]
  ring

theorem normalized_gate (C : Set P) (p q : P) (hs : pairSupports C p q)
    (t : ℝ) (ht : t∈({0,1}:Set ℝ)) (z : P) (hz : z∈C) :
    gate p q (0,t) z := by
  have h := hs t ht z hz
  have hD : 0≤upperNumerator t p q-t*spanHeight p q := by linarith [h.1,h.2]
  have he₁ : det2 (centered p q (0,t)) (centered p q z)=
      2*(t*spanHeight p q-supportRead t p q z) := by
    unfold centered det2 supportRead spanHeight slopeNumerator
    simp [smul_eq_mul]
    ring
  have he₂ : det2 (centered p q (0,t)) (p-q)=
      -2*(upperNumerator t p q-t*spanHeight p q) := by
    unfold centered det2 upperNumerator spanHeight
    simp [smul_eq_mul]
    ring
  unfold gate
  rw [he₁,he₂,abs_mul,abs_mul]
  norm_num
  rw [abs_of_nonneg hD]
  exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩

/-- The determinant test returns to the unchanged original coordinates
with the same nonzero factor. -/
theorem gate_tri (p q x z : P) :
    gate p q x z ↔ |tri (mid p q) x z|≤|tri (mid p q) x p| := by
  have h₁ : det2 (centered p q x) (centered p q z)=4*tri (mid p q) x z := by
    unfold centered tri mid det2
    simp [smul_eq_mul]
    ring
  have h₂ : det2 (centered p q x) (p-q)=4*tri (mid p q) x p := by
    unfold centered tri mid det2
    simp [smul_eq_mul]
    ring
  unfold gate
  rw [h₁,h₂,abs_mul,abs_mul]
  norm_num

theorem gate_affine_iff (f : P ≃ᵃ[ℝ] P) (p q x z : P) :
    gate (f p) (f q) (f x) (f z) ↔ gate p q x z := by
  rw [gate_tri,gate_tri,← affine_mid,tri_affine,tri_affine,abs_mul,abs_mul]
  have hp : 0 < |triFactor f| := abs_pos.mpr (triFactor_ne_zero f)
  exact ⟨fun h => le_of_mul_le_mul_left h hp,fun h => mul_le_mul_of_nonneg_left h hp.le⟩

theorem original_edge_gate (C : Set P) (f : P ≃ᵃ[ℝ] P)
    (a b p q : P) (hfa : f a=(0,0)) (hfb : f b=(0,1))
    (hs : pairSupports (f '' C) (f p) (f q)) :
    ∀ z∈C, gate p q a z ∧ gate p q b z := by
  intro z hz
  constructor
  · apply (gate_affine_iff f p q a z).mp
    rw [hfa]
    exact normalized_gate _ _ _ hs 0 (by simp) _ ⟨z,hz,rfl⟩
  · apply (gate_affine_iff f p q b z).mp
    rw [hfb]
    exact normalized_gate _ _ _ hs 1 (by simp) _ ⟨z,hz,rfl⟩

/-- Four retained cross-readings. The inequality uses only their exact
bilinear relation, not a sample of points. Equality forces both
opposite cross sums to vanish. -/
theorem rectangle_gate (x y z t w : P)
    (hx : 0≤det2 x w) (hy : det2 y w≤0)
    (hxz : |det2 x z|≤|det2 x w|) (hxt : |det2 x t|≤|det2 x w|)
    (hyz : |det2 y z|≤|det2 y w|) (hyt : |det2 y t|≤|det2 y w|) :
    det2 (x-y) (z-t)≤2*det2 (x-y) w ∧
    (det2 (x-y) (z-t)=2*det2 (x-y) w →
      det2 x (z+t)=0 ∧ det2 y (z+t)=0) := by
  rw [abs_of_nonneg hx] at hxz hxt
  rw [abs_of_nonpos hy] at hyz hyt
  have h₁ := (abs_le.mp hxz).2
  have h₂ := (abs_le.mp hxt).1
  have h₃ := (abs_le.mp hyz).1
  have h₄ := (abs_le.mp hyt).2
  have hcross : det2 (x-y) (z-t)=det2 x z-det2 x t-det2 y z+det2 y t := by
    unfold det2; simp; ring
  have hwidth : det2 (x-y) w=det2 x w-det2 y w := by
    unfold det2; simp; ring
  have hsum (a : P) : det2 a (z+t)=det2 a z+det2 a t := by unfold det2; simp; ring
  constructor
  · rw [hcross,hwidth]
    linarith
  · intro hh
    rw [hcross,hwidth] at hh
    rw [hsum,hsum]
    constructor <;> linarith

/-- With the original pair midpoint held fixed, compare the actual
opposite diagonals. Equality retains the midpoint displacement tests. -/
theorem opposite_rectangle (p q x y z t : P)
    (hx : 0≤tri x p q) (hy : tri y p q≤0)
    (hxz : gate p q x z) (hxt : gate p q x t)
    (hyz : gate p q y z) (hyt : gate p q y t) :
    det2 (x-y) (z-t)≤det2 (x-y) (p-q) ∧
    (det2 (x-y) (z-t)=det2 (x-y) (p-q) →
      det2 (centered p q x) (z+t-p-q)=0 ∧
      det2 (centered p q y) (z+t-p-q)=0) := by
  have hx' : 0≤det2 (centered p q x) (p-q) := by rw [centered_side]; linarith
  have hy' : det2 (centered p q y) (p-q)≤0 := by rw [centered_side]; linarith
  have h := rectangle_gate (centered p q x) (centered p q y)
    (centered p q z) (centered p q t) (p-q) hx' hy' hxz hxt hyz hyt
  have h₁ : det2 (centered p q x-centered p q y) (centered p q z-centered p q t)=
      4*det2 (x-y) (z-t) := by unfold centered det2; simp [smul_eq_mul]; ring
  have h₂ : det2 (centered p q x-centered p q y) (p-q)=
      2*det2 (x-y) (p-q) := by unfold centered det2; simp [smul_eq_mul]; ring
  rw [h₁,h₂] at h
  refine ⟨by linarith [h.1],?_⟩
  intro he
  have hr := h.2 (by linarith)
  have hh (a : P) : det2 a (centered p q z+centered p q t)=2*det2 a (z+t-p-q) := by
    unfold centered det2; simp [smul_eq_mul]; ring
  rw [hh,hh] at hr
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem det_antisymm (u v : P) : det2 u v= -det2 v u := by unfold det2; ring
theorem det_neg_right (u v : P) : det2 u (-v)= -det2 u v := by unfold det2; simp; ring
theorem det_neg_left (u v : P) : det2 (-u) v= -det2 u v := by unfold det2; simp; ring

theorem two_independent_zero (u v r : P) (h : det2 u v≠0)
    (hu : det2 u r=0) (hv : det2 v r=0) : r=0 := by
  have h₁ : det2 u v*r.1 = v.1*det2 u r-u.1*det2 v r := by unfold det2; ring
  have h₂ : det2 u v*r.2 = v.2*det2 u r-u.2*det2 v r := by unfold det2; ring
  rw [hu,hv] at h₁ h₂
  exact Prod.ext ((mul_eq_zero.mp (by linarith only [h₁])).resolve_left h)
    ((mul_eq_zero.mp (by linarith only [h₂])).resolve_left h)

theorem common_parallel (u v r : P) (hr : r≠0)
    (hu : det2 u r=0) (hv : det2 v r=0) : det2 u v=0 := by
  by_contra h
  exact hr (two_independent_zero u v r h hu hv)

theorem rectangle_center_difference (p q x y z t : P)
    (hx : det2 (centered p q x) (z+t-p-q)=0)
    (hy : det2 (centered p q y) (z+t-p-q)=0) :
    det2 (x-y) (z+t-p-q)=0 ∧
      det2 (x+y-p-q) (z+t-p-q)=0 := by
  have h₁ : det2 (centered p q x) (z+t-p-q)-det2 (centered p q y) (z+t-p-q)=
      2*det2 (x-y) (z+t-p-q) := by unfold centered det2; simp [smul_eq_mul]; ring
  have h₂ : det2 (centered p q x) (z+t-p-q)+det2 (centered p q y) (z+t-p-q)=
      2*det2 (x+y-p-q) (z+t-p-q) := by unfold centered det2; simp [smul_eq_mul]; ring
  exact ⟨by linarith,by linarith⟩

/-- If every recovered pair is the opposite cyclic pair, the
three diagonal midpoint sums must agree. The proof uses four readings
at a time to compare the three diagonal determinants, then uses their
attained equality to recover the centers. -/
theorem opposite_gate_centers (a b c d e f : P)
    (huv : 0<det2 (a-d) (b-e)) (huw : 0<det2 (a-d) (c-f))
    (hvw : 0<det2 (b-e) (c-f))
    (hACF : 0≤tri a c f) (hDCF : tri d c f≤0)
    (hBCF : 0≤tri b c f) (hECF : tri e c f≤0)
    (hABE : 0≤tri a b e) (hDBE : tri d b e≤0)
    (hBDA : 0≤tri b d a) (hEDA : tri e d a≤0)
    (hCEB : 0≤tri c e b) (hFEB : tri f e b≤0)
    (hA : ∀ x∈({b,c,e,f}:Set P), ∀ z∈({a,b,c,d,e,f}:Set P), gate a d x z)
    (hB : ∀ x∈({a,c,d,f}:Set P), ∀ z∈({a,b,c,d,e,f}:Set P), gate b e x z)
    (hC : ∀ x∈({a,b,d,e}:Set P), ∀ z∈({a,b,c,d,e,f}:Set P), gate c f x z) :
    a+d=b+e ∧ b+e=c+f := by
  have rec₁ := opposite_rectangle c f a d b e hACF hDCF
    (hC a (by simp) b (by simp)) (hC a (by simp) e (by simp))
    (hC d (by simp) b (by simp)) (hC d (by simp) e (by simp))
  have rec₂ := opposite_rectangle b e a d c f hABE hDBE
    (hB a (by simp) c (by simp)) (hB a (by simp) f (by simp))
    (hB d (by simp) c (by simp)) (hB d (by simp) f (by simp))
  have rec₃ := opposite_rectangle c f b e d a hBCF hECF
    (hC b (by simp) d (by simp)) (hC b (by simp) a (by simp))
    (hC e (by simp) d (by simp)) (hC e (by simp) a (by simp))
  have rec₄ := opposite_rectangle d a b e c f hBDA hEDA
    ((gate_swap_pair _ _ _ _).mp (hA b (by simp) c (by simp)))
    ((gate_swap_pair _ _ _ _).mp (hA b (by simp) f (by simp)))
    ((gate_swap_pair _ _ _ _).mp (hA e (by simp) c (by simp)))
    ((gate_swap_pair _ _ _ _).mp (hA e (by simp) f (by simp)))
  have rec₅ := opposite_rectangle e b c f d a hCEB hFEB
    ((gate_swap_pair _ _ _ _).mp (hB c (by simp) d (by simp)))
    ((gate_swap_pair _ _ _ _).mp (hB c (by simp) a (by simp)))
    ((gate_swap_pair _ _ _ _).mp (hB f (by simp) d (by simp)))
    ((gate_swap_pair _ _ _ _).mp (hB f (by simp) a (by simp)))
  have h₁ : det2 (a-d) (b-e)=det2 (a-d) (c-f) := le_antisymm rec₁.1 rec₂.1
  have hswap₁ : det2 (b-e) (d-a)=det2 (a-d) (b-e) := by unfold det2; simp; ring
  have hswap₂ : det2 (c-f) (d-a)=det2 (a-d) (c-f) := by unfold det2; simp; ring
  have hswap₃ : det2 (c-f) (e-b)=det2 (b-e) (c-f) := by unfold det2; simp; ring
  have h₂ : det2 (a-d) (b-e)=det2 (b-e) (c-f) := by
    have h₃ := rec₃.1
    have h₄ := rec₄.1
    rw [hswap₁] at h₃ h₄
    exact le_antisymm h₃ h₄
  have hrec₁ := rec₁.2 h₁
  have hrec₃ := rec₃.2 (by rw [hswap₁,h₂])
  have hrec₅ := rec₅.2 (by rw [hswap₂,hswap₃,← h₁,h₂])
  have hR := rectangle_center_difference c f a d b e hrec₁.1 hrec₁.2
  have hS := rectangle_center_difference c f b e d a hrec₃.1 hrec₃.2
  have hT := rectangle_center_difference e b c f d a hrec₅.1 hrec₅.2
  let R := b+e-c-f
  let S := a+d-c-f
  let T := a+d-b-e
  have hRS : det2 S R=0 := hR.2
  have huR : det2 (a-d) R=0 := hR.1
  have hvS : det2 (b-e) S=0 := by
    have hh := hS.1
    rw [show d+a-c-f=S by unfold S; abel] at hh
    exact hh
  have hwT : det2 (c-f) T=0 := by
    have hh := hT.1
    rw [show d+a-e-b=T by unfold T; abel] at hh
    exact hh
  have hTR : T=S-R := by unfold T S R; abel
  have hR0 : R=0 := by
    by_contra hn
    have huS := common_parallel (a-d) S R hn huR hRS
    have hS0 := two_independent_zero (a-d) (b-e) S (ne_of_gt huv) huS hvS
    have hwR : det2 (c-f) R=0 := by
      rw [hTR,hS0,zero_sub,det_neg_right] at hwT
      linarith
    exact hn (two_independent_zero (a-d) (c-f) R (ne_of_gt huw) huR hwR)
  have hS0 : S=0 := by
    have hwS : det2 (c-f) S=0 := by rwa [hTR,hR0,sub_zero] at hwT
    exact two_independent_zero (b-e) (c-f) S (ne_of_gt hvw) hvS hwS
  have heq₁ : b+e=c+f := by
    unfold R at hR0
    have hh := sub_eq_zero.mp hR0
    rw [← hh]; abel
  have heq₂ : a+d=c+f := by
    unfold S at hS0
    have hh := sub_eq_zero.mp hS0
    rw [← hh]; abel
  exact ⟨heq₂.trans heq₁.symm,heq₁⟩

theorem tri_swap_first (a b c : P) : tri a b c= -tri b a c := by
  unfold tri det2; simp; ring

theorem diagonal_cross_tri (a b d e : P) :
    det2 (a-d) (b-e)=tri d a b-tri d a e := by
  unfold tri det2; simp; ring

/-- The actual pair on an actual normalized edge, with its affine
coordinate map retained. -/
def pairOnEdge (C : Set P) (a b p q : P) : Prop :=
  ∃ g : P ≃ᵃ[ℝ] P, g a=(0,0) ∧ g b=(0,1) ∧ pairSupports (g '' C) (g p) (g q)

theorem pairOnEdge_gate (C : Set P) (a b p q : P) (h : pairOnEdge C a b p q) :
    ∀ z∈C, gate p q a z ∧ gate p q b z := by
  obtain ⟨g,ha,hb,hs⟩ := h
  exact original_edge_gate C g a b p q ha hb hs

theorem hexagon_vertex_set (v : Fin 6 → P) :
    Set.range v=({v 0,v 1,v 2,v 3,v 4,v 5}:Set P) := by
  ext z; constructor
  · rintro ⟨i,rfl⟩
    have h : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
    rcases h i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · intro h
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩

/-- Six opposite-pair edge certificates on a strictly convex cyclic
hexagon force one common midpoint. This is an actual branch of the
original problem; short-diagonal pair choices remain separate. -/
theorem cyclic_opposite_arrangement_centers (v : Fin 6 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v))
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<tri (v i) (v j) (v k))
    (hAB : pairOnEdge C (v 0) (v 1) (v 2) (v 5))
    (hBC : pairOnEdge C (v 1) (v 2) (v 3) (v 0))
    (hCD : pairOnEdge C (v 2) (v 3) (v 4) (v 1))
    (hDE : pairOnEdge C (v 3) (v 4) (v 5) (v 2))
    (hEF : pairOnEdge C (v 4) (v 5) (v 0) (v 3))
    (hFA : pairOnEdge C (v 5) (v 0) (v 1) (v 4)) :
    v 0+v 3=v 1+v 4 ∧ v 1+v 4=v 2+v 5 := by
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let f := v 5
  let V : Set P := {a,b,c,d,e,f}
  have hV : C=convexHull ℝ V := by rw [hC,hexagon_vertex_set]
  have hmem : V⊆C := by rw [hV]; exact subset_convexHull ℝ _
  have h₁ : 0<tri a b d := hpos 0 1 3 (by decide) (by decide)
  have h₂ : 0<tri a d e := hpos 0 3 4 (by decide) (by decide)
  have h₃ : 0<tri a c d := hpos 0 2 3 (by decide) (by decide)
  have h₄ : 0<tri a d f := hpos 0 3 5 (by decide) (by decide)
  have h₅ : 0<tri b c e := hpos 1 2 4 (by decide) (by decide)
  have h₆ : 0<tri b e f := hpos 1 4 5 (by decide) (by decide)
  have huv : 0<det2 (a-d) (b-e) := by
    rw [diagonal_cross_tri,tri_cyclic d a b,tri_swap_first d a e]
    linarith
  have huw : 0<det2 (a-d) (c-f) := by
    rw [diagonal_cross_tri,tri_cyclic d a c,tri_swap_first d a f]
    linarith
  have hvw : 0<det2 (b-e) (c-f) := by
    rw [diagonal_cross_tri,tri_cyclic e b c,tri_swap_first e b f]
    linarith
  have hACF : 0≤tri a c f := (hpos 0 2 5 (by decide) (by decide)).le
  have hDCF : tri d c f≤0 := by
    rw [tri_swap_first]
    exact neg_nonpos.mpr (hpos 2 3 5 (by decide) (by decide)).le
  have hBCF : 0≤tri b c f := (hpos 1 2 5 (by decide) (by decide)).le
  have hECF : tri e c f≤0 := by
    rw [tri_swap_first]
    exact neg_nonpos.mpr (hpos 2 4 5 (by decide) (by decide)).le
  have hABE : 0≤tri a b e := (hpos 0 1 4 (by decide) (by decide)).le
  have hDBE : tri d b e≤0 := by
    rw [tri_swap_first]
    exact neg_nonpos.mpr (hpos 1 3 4 (by decide) (by decide)).le
  have hBDA : 0≤tri b d a := by rw [← tri_cyclic a b d]; exact h₁.le
  have hEDA : tri e d a≤0 := by rw [tri_cyclic e d a,tri_swap_first d a e]; linarith
  have hCEB : 0≤tri c e b := by rw [← tri_cyclic b c e]; exact h₅.le
  have hFEB : tri f e b≤0 := by rw [tri_cyclic f e b,tri_swap_first e b f]; linarith
  have hA : ∀ x∈({b,c,e,f}:Set P),∀ z∈V,gate a d x z := by
    intro x hx z hz
    have hbc := pairOnEdge_gate C b c d a hBC z (hmem hz)
    have hef := pairOnEdge_gate C e f a d hEF z (hmem hz)
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact (gate_swap_pair _ _ _ _).mp hbc.1
    · exact (gate_swap_pair _ _ _ _).mp hbc.2
    · exact hef.1
    · exact hef.2
  have hB : ∀ x∈({a,c,d,f}:Set P),∀ z∈V,gate b e x z := by
    intro x hx z hz
    have hcd := pairOnEdge_gate C c d e b hCD z (hmem hz)
    have hfa := pairOnEdge_gate C f a b e hFA z (hmem hz)
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hfa.2
    · exact (gate_swap_pair _ _ _ _).mp hcd.1
    · exact (gate_swap_pair _ _ _ _).mp hcd.2
    · exact hfa.1
  have hC' : ∀ x∈({a,b,d,e}:Set P),∀ z∈V,gate c f x z := by
    intro x hx z hz
    have hab := pairOnEdge_gate C a b c f hAB z (hmem hz)
    have hde := pairOnEdge_gate C d e f c hDE z (hmem hz)
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hab.1
    · exact hab.2
    · exact (gate_swap_pair _ _ _ _).mp hde.1
    · exact (gate_swap_pair _ _ _ _).mp hde.2
  exact opposite_gate_centers a b c d e f huv huw hvw hACF hDCF hBCF hECF hABE hDBE hBDA hEDA hCEB hFEB hA hB hC'

/-- A common opposite midpoint is an exact central symmetry of the
whole original convex carrier. -/
def mirror (m : P) : P →ᵃ[ℝ] P where
  toFun z := (2:ℝ) • m-z
  linear := -LinearMap.id
  map_vadd' p v := by change (2:ℝ) • m-(v+p)= -v+((2:ℝ) • m-p); abel

theorem common_centers_hull_symmetric (v : Fin 6 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v))
    (h₁ : v 0+v 3=v 1+v 4) (h₂ : v 1+v 4=v 2+v 5) :
    (mirror (mid (v 0) (v 3))) '' C=C := by
  let m := mid (v 0) (v 3)
  have hm : (2:ℝ) • m=v 0+v 3 := by unfold m mid; module
  have h₃ : (2:ℝ) • m=v 1+v 4 := hm.trans h₁
  have h₄ : (2:ℝ) • m=v 2+v 5 := h₃.trans h₂
  have h0 : mirror m (v 0)=v 3 := by change (2:ℝ) • m-v 0=_; rw [hm]; abel
  have h3 : mirror m (v 3)=v 0 := by change (2:ℝ) • m-v 3=_; rw [hm]; abel
  have h1 : mirror m (v 1)=v 4 := by change (2:ℝ) • m-v 1=_; rw [h₃]; abel
  have h4 : mirror m (v 4)=v 1 := by change (2:ℝ) • m-v 4=_; rw [h₃]; abel
  have h2 : mirror m (v 2)=v 5 := by change (2:ℝ) • m-v 2=_; rw [h₄]; abel
  have h5 : mirror m (v 5)=v 2 := by change (2:ℝ) • m-v 5=_; rw [h₄]; abel
  change mirror m '' C=C
  rw [hC,AffineMap.image_convexHull,hexagon_vertex_set]
  congr 1
  simp only [image_insert_eq,image_singleton,h0,h1,h2,h3,h4,h5]
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

/-- On a normalized edge of a strictly convex hexagon, four original
vertices remain. The adjacent-pair obstruction leaves exactly three
unordered possibilities. -/
theorem four_off_edge_pair (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (c d e f p q : P) (hp : p∈C) (hq : q∈C)
    (hp' : 0<p.1) (hq' : 0<q.1) (hpq : p≠q) (hs : pairSupports C p q)
    (hcd : edgeSide C c d) (hde : edgeSide C d e) (hef : edgeSide C e f)
    (hpm : p=c ∨ p=d ∨ p=e ∨ p=f) (hqm : q=c ∨ q=d ∨ q=e ∨ q=f) :
    (p=c ∧ q=e) ∨ (p=e ∧ q=c) ∨ (p=c ∧ q=f) ∨ (p=f ∧ q=c) ∨
      (p=d ∧ q=f) ∨ (p=f ∧ q=d) := by
  have hn := shared_pair_not_adjacent C hc hv hint hconst p q hp hq hp' hq' hpq hs
  rcases hpm with rfl|rfl|rfl|rfl <;> rcases hqm with rfl|rfl|rfl|rfl
  all_goals
    first
    | exact (hpq rfl).elim
    | exact (hn hcd).elim
    | exact (hn hde).elim
    | exact (hn hef).elim
    | exact (hn (edgeSide_symm _ _ _ hcd)).elim
    | exact (hn (edgeSide_symm _ _ _ hde)).elim
    | exact (hn (edgeSide_symm _ _ _ hef)).elim
    | tauto

theorem support_pair_order (C : Set P) (p q : P) (hp : 0<p.1) (hq : 0<q.1)
    (hB : (0,1)∈C) (hs : pairSupports C p q) : 0<upperNumerator 0 p q := by
  have h := (hs 0 (by simp) (0,1) hB).2
  simp only [supportRead,mul_one,mul_zero,sub_zero] at h
  exact (show 0<spanHeight p q from add_pos hp hq).trans_le h

theorem reverse_pair_impossible (C : Set P) (p q : P) (hp : 0<p.1) (hq : 0<q.1)
    (hB : (0,1)∈C) (horder : 0≤upperNumerator 0 p q) :
    ¬ pairSupports C q p := by
  intro h
  have hn := support_pair_order C q p hq hp hB h
  unfold upperNumerator at hn horder
  linarith

theorem hexagon_three_ordered_candidates (C : Set P) (c d e f : P)
    (hC : C=convexHull ℝ ({(0,0),(0,1),c,d,e,f}:Set P))
    (hc : IsCompact C) (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (hside : ∀ z∈C,0≤z.1) (hzero : ∀ z∈C,z.1=0→0≤z.2 ∧ z.2≤1)
    (hc' : 0<c.1) (hd' : 0<d.1) (he' : 0<e.1) (hf' : 0<f.1)
    (hcd : edgeSide C c d) (hde : edgeSide C d e) (hef : edgeSide C e f)
    (hce : 0≤upperNumerator 0 c e) (hcf : 0≤upperNumerator 0 c f)
    (hdf : 0≤upperNumerator 0 d f) :
    pairSupports C c e ∨ pairSupports C c f ∨ pairSupports C d f := by
  let V : Set P := {(0,0),(0,1),c,d,e,f}
  have hV : C=convexHull ℝ V := hC
  have hcv : Convex ℝ C := by rw [hV]; exact convex_convexHull _ _
  have hA : (0,0)∈C := by rw [hV]; exact subset_convexHull ℝ _ (by simp [V])
  have hB : (0,1)∈C := by rw [hV]; exact subset_convexHull ℝ _ (by simp [V])
  have hsh := constant_gives_center_shared C hc hcv hint hconst hside hA hB
  obtain ⟨p,hp,q,hq,hpq,hp',hq',hs⟩ :=
    (polygon_center_vertex_test V C hV hside hzero hA hB).mp hsh
  have hsC : pairSupports C p q := hV.symm ▸ (pair_supports_hull_iff V p q).mpr hs
  have hpC : p∈C := hV.symm ▸ subset_convexHull ℝ V hp
  have hqC : q∈C := hV.symm ▸ subset_convexHull ℝ V hq
  have hoff (z : P) (hz : z∈V) (hz' : 0<z.1) : z=c ∨ z=d ∨ z=e ∨ z=f := by
    simp only [V,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|hh|hh|hh|hh
    · norm_num at hz'
    · norm_num at hz'
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (Or.inl hh))
    · exact Or.inr (Or.inr (Or.inr hh))
  have hpair := four_off_edge_pair C hc hcv hint hconst c d e f p q hpC hqC hp' hq' hpq hsC
    hcd hde hef (hoff p hp hp') (hoff q hq hq')
  rcases hpair with ⟨hp,hq⟩|⟨hp,hq⟩|⟨hp,hq⟩|⟨hp,hq⟩|⟨hp,hq⟩|⟨hp,hq⟩
  · exact Or.inl (by simpa [hp,hq] using hsC)
  · rw [hp,hq] at hsC
    exact (reverse_pair_impossible C c e hc' he' hB hce hsC).elim
  · exact Or.inr (Or.inl (by simpa [hp,hq] using hsC))
  · rw [hp,hq] at hsC
    exact (reverse_pair_impossible C c f hc' hf' hB hcf hsC).elim
  · exact Or.inr (Or.inr (by simpa [hp,hq] using hsC))
  · rw [hp,hq] at hsC
    exact (reverse_pair_impossible C d f hd' hf' hB hdf hsC).elim

theorem cyclic_opposite_arrangement_symmetric (v : Fin 6 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v))
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<tri (v i) (v j) (v k))
    (hAB : pairOnEdge C (v 0) (v 1) (v 2) (v 5))
    (hBC : pairOnEdge C (v 1) (v 2) (v 3) (v 0))
    (hCD : pairOnEdge C (v 2) (v 3) (v 4) (v 1))
    (hDE : pairOnEdge C (v 3) (v 4) (v 5) (v 2))
    (hEF : pairOnEdge C (v 4) (v 5) (v 0) (v 3))
    (hFA : pairOnEdge C (v 5) (v 0) (v 1) (v 4)) :
    (mirror (mid (v 0) (v 3))) '' C=C := by
  have h := cyclic_opposite_arrangement_centers v C hC hpos hAB hBC hCD hDE hEF hFA
  exact common_centers_hull_symmetric v C hC h.1 h.2

#print axioms gate_swap_pair
#print axioms centered_side
#print axioms normalized_gate
#print axioms gate_tri
#print axioms gate_affine_iff
#print axioms original_edge_gate
#print axioms rectangle_gate
#print axioms opposite_rectangle
#print axioms two_independent_zero
#print axioms common_parallel
#print axioms rectangle_center_difference
#print axioms opposite_gate_centers
#print axioms tri_swap_first
#print axioms diagonal_cross_tri
#print axioms pairOnEdge_gate
#print axioms hexagon_vertex_set
#print axioms cyclic_opposite_arrangement_centers
#print axioms common_centers_hull_symmetric
#print axioms four_off_edge_pair
#print axioms support_pair_order
#print axioms reverse_pair_impossible
#print axioms hexagon_three_ordered_candidates
#print axioms cyclic_opposite_arrangement_symmetric
end HexagonOppositePairs
