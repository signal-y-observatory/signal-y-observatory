import SharedEdgeVertexPair
import QuadrilateralEdgeStrip

open Set MeasureTheory
open scoped ENNReal
namespace PentagonPairRestriction
open ReflectedAreaConvexity ReflectedAreaEquality SharedEdgeVertexPair QuadrilateralEdgeStrip

def det2 (u v : P) : ℝ := u.1*v.2-u.2*v.1

/-- The actual supporting edge has all original points on one side.
The sign records orientation rather than assuming a particular labeling. -/
def edgeSide (C : Set P) (a b : P) : Prop :=
  a∈C ∧ b∈C ∧ a≠b ∧
  ∃ s : ℝ, (s=1 ∨ s= -1) ∧ ∀ z∈C, 0≤s*det2 (b-a) (z-a)

def constantBoundary (C : Set P) : Prop :=
  ∃ r : ℝ≥0∞, ∀ z∈frontier C, volume (hullAt C z)=r

theorem edgeSide_symm (C : Set P) (a b : P) :
    edgeSide C a b → edgeSide C b a := by
  rintro ⟨ha,hb,hab,s,hs,h⟩
  refine ⟨hb,ha,Ne.symm hab,-s,?_,?_⟩
  · rcases hs with rfl|rfl <;> norm_num
  · intro z hz
    have he : det2 (a-b) (z-b) = -det2 (b-a) (z-a) := by
      unfold det2; simp; ring
    rw [he,neg_mul, mul_neg,neg_neg]
    exact h z hz

/-- A genuine supporting edge gives an invertible coordinates chart
with the two original sites at (0,0),(0,1). -/
theorem edge_chart (C : Set P) (a b : P) (h : edgeSide C a b) :
    ∃ f : P ≃ᵃ[ℝ] P, f a=(0,0) ∧ f b=(0,1) ∧
      ∀ z∈C, 0≤(f z).1 := by
  obtain ⟨ha,hb,hab,s,hs,hside⟩ := h
  let v : P := b-a
  let u : P := (-s*v.2,s*v.1)
  have hss : s*s=1 := by rcases hs with rfl|rfl <;> norm_num
  have hv : v≠0 := by
    intro hzero
    exact hab (sub_eq_zero.mp hzero).symm
  have hpos : 0<v.1^2+v.2^2 := by
    by_contra! hn
    have hv1 : v.1=0 := by nlinarith [sq_nonneg v.2]
    have hv2 : v.2=0 := by nlinarith [sq_nonneg v.1]
    exact hv (Prod.ext hv1 hv2)
  have hdet : u.1*v.2-u.2*v.1≠0 := by
    change -s*v.2*v.2-s*v.1*v.1≠0
    have he : -s*v.2*v.2-s*v.1*v.1 = -s*(v.1^2+v.2^2) := by ring
    rw [he]
    exact mul_ne_zero (by rcases hs with rfl|rfl <;> norm_num) (ne_of_gt hpos)
  let g := diagonalPlacement a u v hdet
  have hga : g (0,0)=a := by
    change diagonalPlacement a u v hdet (0,0)=a
    rw [diagonalPlacement_formula]
    simp
  have hgb : g (0,1)=b := by
    change diagonalPlacement a u v hdet (0,1)=b
    rw [diagonalPlacement_formula]
    simp [v]
  refine ⟨g.symm,by rw [← hga]; simp,by rw [← hgb]; simp,?_⟩
  intro z hz
  let w := g.symm z
  have hw : z=a+w.1 • u+w.2 • v := by
    have he := diagonalPlacement_formula a u v hdet w
    change g w = _ at he
    rw [show g w=z by simp [w]] at he
    exact he
  have hcalc : s*det2 (b-a) (z-a)=w.1*(v.1^2+v.2^2) := by
    change s*det2 v (z-a)=_
    rw [hw]
    unfold det2
    have he : (a+w.1 • u+w.2 • v-a)=w.1 • u+w.2 • v := by abel
    rw [he]
    simp only [Prod.fst_add,Prod.snd_add]
    change s*(v.1*(w.1*(s*v.1)+w.2*v.2)-v.2*(w.1*(-s*v.2)+w.2*v.1))=_
    calc
      _ = s*s*(w.1*(v.1^2+v.2^2)) := by ring
      _ = _ := by rw [hss,one_mul]
  have hn := hside z hz
  rw [hcalc] at hn
  exact nonneg_of_mul_nonneg_left hn hpos

/-- A shear changes only the longitudinal coordinate, keeping the
supporting edge and exact height fixed. -/
noncomputable def shear (k : ℝ) : P ≃ₗ[ℝ] P where
  toFun p := (p.1,p.2+k*p.1)
  invFun p := (p.1,p.2-k*p.1)
  left_inv p := by apply Prod.ext <;> simp
  right_inv p := by apply Prod.ext <;> simp
  map_add' p q := by
    apply Prod.ext
    · simp
    · simp [mul_add]; abel
  map_smul' a p := by
    apply Prod.ext
    · simp
    · simp [smul_eq_mul]; ring

/-- A supporting edge whose own endpoints achieve opposite supporting
values has the forbidden strip, in an exact recoverable chart. -/
theorem antipodal_edge_has_strip (C : Set P) (a b : P) (h : edgeSide C a b)
    (L : P →ₗ[ℝ] ℝ) (hab : L a<L b)
    (hL : ∀ z∈C, L a≤L z ∧ L z≤L b) :
    ∃ f : P ≃ᵃ[ℝ] P, f a=(0,0) ∧ f b=(0,1) ∧ f '' C ⊆ strip := by
  obtain ⟨e,hea,heb,hside⟩ := edge_chart C a b h
  let d := L b-L a
  have hd : 0<d := sub_pos.mpr hab
  let u : P := e.symm.linear (1,0)
  let v : P := e.symm.linear (0,1)
  have ha' : e.symm 0=a := by change e.symm (0,0)=a; rw [← hea]; simp
  have hb' : e.symm (0,1)=b := by rw [← heb]; simp
  have hv : L v=d := by
    have hh := affine_formula e.symm (0,1)
    rw [ha',hb'] at hh
    change b=v+a at hh
    unfold d
    rw [hh,map_add]
    linarith
  let k := L u/d
  let f := e.trans (shear k).toAffineEquiv
  have hfa : f a=(0,0) := by change shear k (e a)=_; rw [hea]; simp [shear]
  have hfb : f b=(0,1) := by change shear k (e b)=_; rw [heb]; simp [shear]
  refine ⟨f,hfa,hfb,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let w := e z
  have hw : z=w.1 • u+w.2 • v+a := by
    have he := affine_formula e.symm w
    rw [ha'] at he
    rw [show e.symm w=z by simp [w]] at he
    rw [he]
    have hp : w=w.1 • ((1,0):P)+w.2 • ((0,1):P) := by apply Prod.ext <;> simp
    have hh : e.symm.linear w=w.1 • u+w.2 • v := by
      calc
        _ = e.symm.linear (w.1 • ((1,0):P)+w.2 • ((0,1):P)) := congrArg e.symm.linear hp
        _ = _ := by rw [map_add,map_smul,map_smul]
    rw [hh]
  have hread : L z-L a=d*(w.2+k*w.1) := by
    rw [hw,map_add,map_add,map_smul,map_smul,hv]
    simp only [smul_eq_mul]
    have hk : d*k=L u := by
      change d*(L u/d)=L u
      field_simp [ne_of_gt hd]
    calc
      _ = d*w.2+(d*k)*w.1 := by rw [hk]; ring
      _ = _ := by ring
  have hread₁ := (hL z hz).1
  have hread₂ := (hL z hz).2
  have hlow : 0≤w.2+k*w.1 := by
    apply nonneg_of_mul_nonneg_right (a:=d) _ hd
    rw [← hread]; linarith
  have hupp : w.2+k*w.1≤1 := by
    apply le_of_mul_le_mul_left _ hd
    rw [← hread,mul_one]
    unfold d
    linarith
  change 0≤w.1 ∧ 0≤w.2+k*w.1 ∧ w.2+k*w.1≤1
  exact ⟨hside z hz,hlow,hupp⟩

theorem antipodal_edge_not_constant (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (a b : P) (h : edgeSide C a b)
    (L : P →ₗ[ℝ] ℝ) (hab : L a<L b)
    (hL : ∀ z∈C, L a≤L z ∧ L z≤L b) :
    ¬ constantBoundary C := by
  obtain ⟨f,hfa,hfb,hs⟩ := antipodal_edge_has_strip C a b h L hab hL
  obtain ⟨ha,hb,hm,hlt⟩ :=
    affine_strip_strict_drop C hc hv hint f a b h.1 h.2.1 hfa hfb hs
  rintro ⟨r,hr⟩
  rw [hr _ ha,hr _ hb,hr _ hm,← add_mul] at hlt
  have he : ENNReal.ofReal (1/2)+ENNReal.ofReal (1/2)=1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [he,one_mul] at hlt
  exact (lt_irrefl r) hlt

/-- A shared original vertex pair can never itself be a supporting edge
of a body with constant boundary area. -/
theorem shared_pair_not_adjacent (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (p q : P) (hp : p∈C) (_hq : q∈C) (hp' : 0<p.1) (hq' : 0<q.1)
    (hpq : p≠q) (hs : pairSupports C p q) :
    ¬ edgeSide C p q := by
  intro hedge
  have hu := pair_unique_max_min C p q (add_pos hp' hq') hs
  let L := doubleRead p q
  have hab : L q<L p := by
    have h := (hu p hp).2
    exact lt_of_le_of_ne h.1 (fun he => hpq (h.2 he.symm))
  have hbounds : ∀ z∈C, L q≤L z ∧ L z≤L p := fun z hz =>
    ⟨(hu z hz).2.1,(hu z hz).1.1⟩
  exact antipodal_edge_not_constant C hc hv hint q p (edgeSide_symm C p q hedge) L hab hbounds hconst

/-- The entire original boundary reading being constant gives equality
at the two endpoints and the midpoint of this actual supporting edge. -/
theorem constant_gives_center_shared (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (hside : ∀ z∈C, 0≤z.1) (hA : (0,0)∈C) (hB : (0,1)∈C) :
    shared (liftedReflection C 0) 0 0 1 := by
  have hfront (x : ℝ) (hx : (0,x)∈C) : (0,x)∈frontier C := by
    have hsub : C⊆Ici (0:ℝ) ×ˢ (univ:Set ℝ) := fun p hp => ⟨hside p hp,mem_univ _⟩
    rw [frontier,hc.isClosed.closure_eq]
    refine ⟨hx,?_⟩
    intro h
    have hh := interior_mono hsub h
    rw [interior_prod_eq,interior_Ici] at hh
    exact (lt_irrefl (0:ℝ)) hh.1
  have hM : (0,1/2)∈C := by
    have h := hv hA hB (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
      (show (1/2:ℝ)+1/2=1 by norm_num)
    have hh : (1/2:ℝ) • ((0,0):P)+(1/2:ℝ) • ((0,1):P)=(0,1/2) := by norm_num
    rwa [hh] at h
  obtain ⟨r,hr⟩ := hconst
  have he (t : ℝ) : reflectedHull C 0 t=hullAt C (0,t) := by simp [reflectedHull,hullAt,horizontalAnchor]
  apply (reflected_midpoint_iff_shared_all C 0 hc hv hint).mp _ 0
  rw [he,he,he,hr _ (hfront _ hM),hr _ (hfront _ hA),hr _ (hfront _ hB),← add_mul]
  have hsum : ENNReal.ofReal (1/2)+ENNReal.ofReal (1/2)=1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [hsum,one_mul]

/-- In a pentagon the three off-edge vertices are consecutive. If the
shared pair is not an edge, only the first and last of these remain. -/
theorem three_off_edge_pair (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (c d e p q : P) (hp : p∈C) (hq : q∈C)
    (hp' : 0<p.1) (hq' : 0<q.1) (hpq : p≠q) (hs : pairSupports C p q)
    (hcd : edgeSide C c d) (hde : edgeSide C d e)
    (hpm : p=c ∨ p=d ∨ p=e) (hqm : q=c ∨ q=d ∨ q=e) :
    (p=c ∧ q=e) ∨ (p=e ∧ q=c) := by
  have hne := shared_pair_not_adjacent C hc hv hint hconst p q hp hq hp' hq' hpq hs
  rcases hpm with rfl|rfl|rfl <;> rcases hqm with rfl|rfl|rfl
  · exact (hpq rfl).elim
  · exact (hne hcd).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact (hne (edgeSide_symm _ _ _ hcd)).elim
  · exact (hpq rfl).elim
  · exact (hne hde).elim
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (hne (edgeSide_symm _ _ _ hde)).elim
  · exact (hpq rfl).elim

/-- The edge from A to E fixes the orientation of the remaining pair:
at A the cross determinant of C and E has the sign of the original body. -/
theorem pentagon_pair_orientation (C : Set P) (c e : P) (hc : c∈C) (he' : 0<e.1)
    (hB : (0,1)∈C) (hae : edgeSide C (0,0) e) :
    0≤upperNumerator 0 c e := by
  obtain ⟨_,_,_,s,hs,hside⟩ := hae
  have hb := hside (0,1) hB
  have hcc := hside c hc
  have hs' : s=1 := by
    rcases hs with rfl|rfl
    · rfl
    · unfold det2 at hb
      simp at hb
      linarith
  rw [hs'] at hcc
  unfold det2 at hcc
  simp at hcc
  unfold upperNumerator
  linarith

/-- For this normalized edge of a convex pentagon, the vertex pair is
not just finite: it is forced to be C (upper) and E (lower), opposite
ends of the three-vertex chain. -/
theorem pentagon_forced_pair (C : Set P) (c d e : P)
    (hC : C=convexHull ℝ ({(0,0),(0,1),c,d,e}:Set P))
    (hc : IsCompact C) (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (hside : ∀ z∈C, 0≤z.1) (hzero : ∀ z∈C, z.1=0 → 0≤z.2 ∧ z.2≤1)
    (hc' : 0<c.1) (he' : 0<e.1)
    (hcd : edgeSide C c d) (hde : edgeSide C d e) (hae : edgeSide C (0,0) e) :
    pairSupports C c e := by
  let V : Set P := {(0,0),(0,1),c,d,e}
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
  have hoff (z : P) (hz : z∈V) (hz' : 0<z.1) : z=c ∨ z=d ∨ z=e := by
    simp only [V,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|hh|hh|hh
    · norm_num at hz'
    · norm_num at hz'
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hh)
  have hpair := three_off_edge_pair C hc hcv hint hconst c d e p q hpC hqC hp' hq' hpq hsC hcd hde
    (hoff p hp hp') (hoff q hq hq')
  rcases hpair with ⟨hpc,hqe⟩|⟨hpe,hqc⟩
  · simpa [hpc,hqe] using hsC
  · rw [hpe,hqc] at hsC
    have h := (hsC 0 (by simp) (0,1) hB).2
    have hangle := pentagon_pair_orientation C c e hcd.1 he' hB hae
    simp only [supportRead,mul_one,mul_zero,sub_zero] at h
    unfold upperNumerator at h hangle
    unfold spanHeight at h
    nlinarith

/-- The forced pair gives two exact area constraints. In unscaled
edge coordinates these are the two diagonal-triangle determinants
dominating the sum of the two endpoint ear determinants. -/
theorem forced_pair_determinants (C : Set P) (c e : P)
    (hA : (0,0)∈C) (hB : (0,1)∈C) (hs : pairSupports C c e) :
    spanHeight c e≤upperNumerator 0 c e ∧
      spanHeight c e≤upperNumerator 0 c e+c.1-e.1 := by
  have h₀ := (hs 0 (by simp) (0,1) hB).2
  have h₁ := (hs 1 (by simp) (0,0) hA).1
  simp only [supportRead,mul_one,mul_zero,sub_zero] at h₀ h₁
  exact ⟨h₀,by unfold upperNumerator spanHeight at *; linarith⟩

def tri (a b c : P) : ℝ := det2 (b-a) (c-a)

theorem tri_cyclic (a b c : P) : tri a b c=tri b c a := by
  unfold tri det2; simp; ring

/-- The actual triangle determinants in a common affine chart satisfy
this exact rank-two relation. No coordinate sample is required. -/
theorem pentagon_determinant_identity (a b c d e : P) :
    tri a c e*tri a b d=tri e a b*tri a c d+tri a b c*tri d e a := by
  unfold tri det2; simp; ring

/-- Work backward from a largest alternating-vertex triangle.
The two edge constraints cannot coexist with its maximality. -/
theorem maximal_triangle_contradiction (a b c d e : P)
    (hv : 0<tri e a b) (hy : 0<tri d e a)
    (hT : 0<tri a c e)
    (hmax : tri a c d≤tri a c e)
    (hAB : tri e a b+tri a b c≤tri a c e)
    (hEA : tri e a b+tri d e a≤tri a b d) : False := by
  have hw : tri a b c<tri a c e := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hmax hv.le
  have h₂ := mul_lt_mul_of_pos_right hw hy
  have hI := pentagon_determinant_identity a b c d e
  have hmul := mul_le_mul_of_nonneg_left hEA hT.le
  nlinarith only [h₁,h₂,hI,hmul]

def ear (v : Fin 5 → P) (i : Fin 5) : ℝ := tri (v (i+4)) (v i) (v (i+1))
def wide (v : Fin 5 → P) (i : Fin 5) : ℝ := tri (v i) (v (i+2)) (v (i+4))

/-- All five cyclic gates cannot be simultaneously satisfied. The proof
selects one maximal triangle, then applies only its two relevant edges. -/
theorem cyclic_pentagon_determinant_obstruction (v : Fin 5 → P)
    (he : ∀ i, 0<ear v i)
    (hfirst : ∀ i, ear v i+ear v (i+1)≤wide v i)
    (hsecond : ∀ i, ear v i+ear v (i+1)≤wide v (i+2)) : False := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5)) (wide v) Finset.univ_nonempty
  let a := v i
  let b := v (i+1)
  let c := v (i+2)
  let d := v (i+3)
  let e := v (i+4)
  have h0 : ear v i=tri e a b := rfl
  have h1 : ear v (i+1)=tri a b c := by
    unfold ear a b c
    simp [add_assoc,show (1:Fin 5)+4=0 by decide,show (1:Fin 5)+1=2 by decide]
  have h4 : ear v (i+4)=tri d e a := by
    unfold ear d e a
    simp [add_assoc,show (4:Fin 5)+4=3 by decide,show (4:Fin 5)+1=0 by decide]
  have hw0 : wide v i=tri a c e := rfl
  have hw1 : wide v (i+1)=tri a b d := by
    unfold wide a b d
    simp [add_assoc,show (1:Fin 5)+2=3 by decide,show (1:Fin 5)+4=0 by decide]
    exact (tri_cyclic _ _ _).symm
  have hw3 : wide v (i+3)=tri a c d := by
    unfold wide a c d
    simp [add_assoc,show (3:Fin 5)+2=0 by decide,show (3:Fin 5)+4=2 by decide]
    exact tri_cyclic _ _ _
  have hmax := hi (i+3) (Finset.mem_univ _)
  rw [hw3,hw0] at hmax
  have hAB := hfirst i
  rw [h0,h1,hw0] at hAB
  have hEA := hsecond (i+4)
  simp only [add_assoc,show (4:Fin 5)+1=0 by decide,show (4:Fin 5)+2=1 by decide,add_zero] at hEA
  rw [h4,h0,hw1] at hEA
  have hT : 0<tri a c e := by linarith [he i,he (i+1),h0,h1]
  exact maximal_triangle_contradiction a b c d e (h0 ▸ he i) (h4 ▸ he (i+4)) hT hmax hAB (by linarith)

/-- Affine transport of the signed triangle determinants, with one
common nonzero factor for the whole original body. -/
def triFactor (f : P ≃ᵃ[ℝ] P) : ℝ :=
  det2 (f.linear (1,0)) (f.linear (0,1))

theorem linear_pair_formula (f : P →ₗ[ℝ] P) (p : P) :
    f p=p.1 • f (1,0)+p.2 • f (0,1) := by
  have he : p=p.1 • ((1,0):P)+p.2 • ((0,1):P) := by apply Prod.ext <;> simp
  calc
    _ = f (p.1 • ((1,0):P)+p.2 • ((0,1):P)) := congrArg f he
    _ = _ := by rw [map_add,map_smul,map_smul]

theorem tri_affine (f : P ≃ᵃ[ℝ] P) (a b c : P) :
    tri (f a) (f b) (f c)=triFactor f*tri a b c := by
  unfold tri triFactor
  have hsub (x y : P) : f x-f y=f.linear (x-y) := by
    rw [affine_formula f x,affine_formula f y,map_sub]; abel
  rw [hsub,hsub]
  change det2 (f.linear.toLinearMap (b-a)) (f.linear.toLinearMap (c-a))=_
  rw [linear_pair_formula f.linear.toLinearMap (b-a),linear_pair_formula f.linear.toLinearMap (c-a)]
  unfold det2
  simp
  ring

theorem triFactor_ne_zero (f : P ≃ᵃ[ℝ] P) : triFactor f≠0 := by
  intro h
  have he := tri_affine f (f.symm (0,0)) (f.symm (1,0)) (f.symm (0,1))
  simp [h,tri,det2] at he

theorem edgeSide_image (C : Set P) (f : P ≃ᵃ[ℝ] P) (a b : P)
    (h : edgeSide C a b) : edgeSide (f '' C) (f a) (f b) := by
  obtain ⟨ha,hb,hab,s,hs,hside⟩ := h
  refine ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,fun hh => hab (f.injective hh),?_⟩
  by_cases hpos : 0≤triFactor f
  · refine ⟨s,hs,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change 0≤s*tri (f a) (f b) (f z)
    rw [tri_affine]
    have hh := mul_nonneg hpos (hside z hz)
    change 0≤triFactor f*(s*tri a b z) at hh
    nlinarith
  · refine ⟨-s,?_,?_⟩
    · rcases hs with rfl|rfl <;> norm_num
    · rintro _ ⟨z,hz,rfl⟩
      change 0≤(-s)*tri (f a) (f b) (f z)
      rw [tri_affine]
      have hh := mul_nonneg (show 0≤ -triFactor f by linarith) (hside z hz)
      change 0≤(-triFactor f)*(s*tri a b z) at hh
      nlinarith

theorem constantBoundary_image (C : Set P) (f : P ≃ᵃ[ℝ] P)
    (h : constantBoundary C) : constantBoundary (f '' C) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨ENNReal.ofReal |LinearMap.det f.linear.toLinearMap| * r,?_⟩
  intro z hz
  change z∈frontier ((affineHomeo f) '' C) at hz
  rw [← (affineHomeo f).image_frontier] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  change volume (hullAt (f '' C) (f x))=_
  rw [← affine_hullAt,affine_volume,hr _ hx]

/-- A normalized edge chart has exactly the original zero-height
segment: positive-height generators cannot create new zero-height sites. -/
theorem zero_face_bounds (c d e : P) (hc : 0<c.1) (hd : 0<d.1) (he : 0<e.1) :
    ∀ p∈convexHull ℝ ({(0,0),(0,1),c,d,e}:Set P), p.1=0 → 0≤p.2 ∧ p.2≤1 := by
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
  have hsub : ({(0,0),(0,1),c,d,e}:Set P)⊆S := by
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · norm_num [S]
    · norm_num [S]
    · exact ⟨hc.le,fun h => (ne_of_gt hc h).elim⟩
    · exact ⟨hd.le,fun h => (ne_of_gt hd h).elim⟩
    · exact ⟨he.le,fun h => (ne_of_gt he h).elim⟩
  exact fun p hp => (convexHull_min hsub hs hp).2

/-- Carry the normalized pair constraints back to the original
pentagon. Orientations may change, but all determinants scale together. -/
theorem pentagon_original_edge_constraints (C : Set P) (a b c d e : P)
    (hC : C=convexHull ℝ ({a,b,c,d,e}:Set P))
    (hcompact : IsCompact C) (hint : (interior C).Nonempty) (hconst : constantBoundary C)
    (hab : edgeSide C a b) (hcd : edgeSide C c d)
    (hde : edgeSide C d e) (hae : edgeSide C a e)
    (hCpos : 0<tri a b c) (hDpos : 0<tri a b d) (hEpos : 0<tri a b e) :
    tri e a b+tri a b c≤tri a c e ∧ tri e a b+tri a b c≤tri b c e := by
  obtain ⟨f,hfa,hfb,hside⟩ := edge_chart C a b hab
  let C' := f '' C
  let c' := f c
  let d' := f d
  let e' := f e
  have hC' : C'=convexHull ℝ ({(0,0),(0,1),c',d',e'}:Set P) := by
    change f.toAffineMap '' C=_
    rw [hC,AffineMap.image_convexHull]
    change convexHull ℝ (f '' ({a,b,c,d,e}:Set P))=_
    simp [image_insert_eq,image_singleton,hfa,hfb,c',d',e']
  have hc' : IsCompact C' := hcompact.image (affine_continuous f)
  have hint' : (interior C').Nonempty := by
    change (interior ((affineHomeo f) '' C)).Nonempty
    rw [← (affineHomeo f).image_interior]
    exact hint.image _
  have hside' : ∀ z∈C', 0≤z.1 := by rintro _ ⟨z,hz,rfl⟩; exact hside z hz
  have hcv : c∈C := by rw [hC]; exact subset_convexHull ℝ _ (by simp)
  have hdv : d∈C := by rw [hC]; exact subset_convexHull ℝ _ (by simp)
  have hev : e∈C := by rw [hC]; exact subset_convexHull ℝ _ (by simp)
  have hfneg : triFactor f<0 := by
    have h := tri_affine f a b c
    rw [hfa,hfb] at h
    have hzero : -(f c).1=triFactor f*tri a b c := by
      simpa [tri,det2] using h
    have hn : triFactor f*tri a b c≤0 := by rw [← hzero]; linarith [hside c hcv]
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_left hn hCpos) (triFactor_ne_zero f)
  have hpositive (z : P) (hz : 0<tri a b z) : 0<(f z).1 := by
    have h := tri_affine f a b z
    rw [hfa,hfb] at h
    have hzero : -(f z).1=triFactor f*tri a b z := by simpa [tri,det2] using h
    have hneg := mul_neg_of_neg_of_pos hfneg hz
    linarith
  have hcd' : edgeSide C' c' d' := edgeSide_image C f c d hcd
  have hde' : edgeSide C' d' e' := edgeSide_image C f d e hde
  have hae' : edgeSide C' (0,0) e' := by rw [← hfa]; exact edgeSide_image C f a e hae
  have hpair := pentagon_forced_pair C' c' d' e' hC' hc' hint' (constantBoundary_image C f hconst)
    hside' (hC'.symm ▸ zero_face_bounds c' d' e' (hpositive c hCpos) (hpositive d hDpos) (hpositive e hEpos))
    (hpositive c hCpos) (hpositive e hEpos) hcd' hde' hae'
  have hA : (0,0)∈C' := ⟨a,hab.1,hfa⟩
  have hB : (0,1)∈C' := ⟨b,hab.2.1,hfb⟩
  have hineq := forced_pair_determinants C' c' e' hA hB hpair
  have h₁ : tri (f a) (f c) (f e) ≤ tri (f e) (f a) (f b)+tri (f a) (f b) (f c) := by
    rw [hfa,hfb]
    have hh := hineq.1
    change spanHeight (f c) (f e)≤upperNumerator 0 (f c) (f e) at hh
    unfold spanHeight upperNumerator at hh
    unfold tri det2
    simp
    linarith
  have h₂ : tri (f b) (f c) (f e) ≤ tri (f e) (f a) (f b)+tri (f a) (f b) (f c) := by
    rw [hfa,hfb]
    have hh := hineq.2
    change spanHeight (f c) (f e)≤upperNumerator 0 (f c) (f e)+(f c).1-(f e).1 at hh
    unfold spanHeight upperNumerator at hh
    unfold tri det2
    simp
    linarith
  rw [tri_affine,tri_affine,tri_affine,← mul_add] at h₁ h₂
  constructor
  · exact le_of_mul_le_mul_left (by simpa only [neg_mul,neg_le_neg_iff] using h₁ :
        (-triFactor f)*(tri e a b+tri a b c)≤(-triFactor f)*tri a c e) (by linarith)
  · exact le_of_mul_le_mul_left (by simpa only [neg_mul,neg_le_neg_iff] using h₂ :
        (-triFactor f)*(tri e a b+tri a b c)≤(-triFactor f)*tri b c e) (by linarith)

/-- A cyclic list of five vertices has exactly the same original
carrier after changing the starting vertex. -/
theorem cyclic_vertex_set (v : Fin 5 → P) (i : Fin 5) :
    Set.range v=({v i,v (i+1),v (i+2),v (i+3),v (i+4)}:Set P) := by
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    have h : ∀ i j : Fin 5, j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 := by decide
    rcases h i j with rfl|rfl|rfl|rfl|rfl <;> simp
  · intro hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact ⟨i,rfl⟩
    · exact ⟨i+1,rfl⟩
    · exact ⟨i+2,rfl⟩
    · exact ⟨i+3,rfl⟩
    · exact ⟨i+4,rfl⟩

/-- Every strictly convex cyclic pentagon (actual supporting sides,
positive off-edge triangle determinants) fails constant reflected area.
The proof joins the original edge charts to the maximal-triangle gate. -/
theorem strict_pentagon_not_constant (v : Fin 5 → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v))
    (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hedge : ∀ i, edgeSide C (v i) (v (i+1)))
    (hpos : ∀ i (j : Fin 5), j≠i → j≠i+1 → 0<tri (v i) (v (i+1)) (v j)) :
    ¬ constantBoundary C := by
  intro hconst
  have hne (i : Fin 5) (k : Fin 5) (hk : k≠0) : i+k≠i := by
    exact fun h => hk (add_left_cancel (h.trans (add_zero i).symm))
  have hne' (i : Fin 5) (k : Fin 5) (hk : k≠1) : i+k≠i+1 :=
    fun h => hk (add_left_cancel h)
  have hear : ∀ i, 0<ear v i := by
    intro i
    have h := hpos (i+4) (i+1) (by
      intro he
      exact (show (1:Fin 5)≠4 by decide) (add_left_cancel he)) (by
      simp only [add_assoc,show (4:Fin 5)+1=0 by decide,add_zero]
      exact hne i 1 (by decide))
    simpa only [ear,add_assoc,show (4:Fin 5)+1=0 by decide,add_zero] using h
  have hgate (i : Fin 5) :
      ear v i+ear v (i+1)≤wide v i ∧ ear v i+ear v (i+1)≤wide v (i+2) := by
    have hCs : C=convexHull ℝ ({v i,v (i+1),v (i+2),v (i+3),v (i+4)}:Set P) := by
      rw [hC,cyclic_vertex_set]
    have hcd : edgeSide C (v (i+2)) (v (i+3)) := by
      simpa only [add_assoc,show (2:Fin 5)+1=3 by decide] using hedge (i+2)
    have hde : edgeSide C (v (i+3)) (v (i+4)) := by
      simpa only [add_assoc,show (3:Fin 5)+1=4 by decide] using hedge (i+3)
    have hea : edgeSide C (v (i+4)) (v i) := by
      simpa only [add_assoc,show (4:Fin 5)+1=0 by decide,add_zero] using hedge (i+4)
    have h := pentagon_original_edge_constraints C _ _ _ _ _ hCs hc hint hconst (hedge i) hcd hde
      (edgeSide_symm _ _ _ hea)
      (hpos i (i+2) (hne i 2 (by decide)) (hne' i 2 (by decide)))
      (hpos i (i+3) (hne i 3 (by decide)) (hne' i 3 (by decide)))
      (hpos i (i+4) (hne i 4 (by decide)) (hne' i 4 (by decide)))
    have hfirst : ear v (i+1)=tri (v i) (v (i+1)) (v (i+2)) := by
      unfold ear
      simp [add_assoc,show (1:Fin 5)+4=0 by decide,show (1:Fin 5)+1=2 by decide]
    have hsecond : wide v (i+2)=tri (v (i+1)) (v (i+2)) (v (i+4)) := by
      unfold wide
      simp [add_assoc,show (2:Fin 5)+2=4 by decide,show (2:Fin 5)+4=1 by decide]
      exact (tri_cyclic _ _ _).symm
    rw [hfirst,hsecond]
    exact h
  exact cyclic_pentagon_determinant_obstruction v hear (fun i => (hgate i).1) (fun i => (hgate i).2)

#print axioms edgeSide_symm
#print axioms edge_chart
#print axioms antipodal_edge_has_strip
#print axioms antipodal_edge_not_constant
#print axioms shared_pair_not_adjacent
#print axioms constant_gives_center_shared
#print axioms three_off_edge_pair
#print axioms pentagon_pair_orientation
#print axioms pentagon_forced_pair
#print axioms forced_pair_determinants
#print axioms tri_cyclic
#print axioms pentagon_determinant_identity
#print axioms maximal_triangle_contradiction
#print axioms cyclic_pentagon_determinant_obstruction
#print axioms linear_pair_formula
#print axioms tri_affine
#print axioms triFactor_ne_zero
#print axioms edgeSide_image
#print axioms constantBoundary_image
#print axioms zero_face_bounds
#print axioms pentagon_original_edge_constraints
#print axioms cyclic_vertex_set
#print axioms strict_pentagon_not_constant
end PentagonPairRestriction
