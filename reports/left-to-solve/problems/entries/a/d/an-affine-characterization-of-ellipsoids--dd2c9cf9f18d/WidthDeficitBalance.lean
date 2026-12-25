import QuadrilateralEdgeStrip
import SharedEdgeVertexPair
import Mathlib.MeasureTheory.Measure.Haar.Unique
import ReflectedSupportingEdge
open Set MeasureTheory
open scoped ENNReal Pointwise
namespace WidthDeficitBalance
open ReflectedAreaConvexity QuadrilateralEdgeStrip SharedEdgeVertexPair

def coreRect (h U : ℝ) : Set P := Icc (-h) h ×ˢ Icc (-U) U
def rightTail (C : Set P) (h : ℝ) : Set P := C ∩ {z | h<z.1}
def leftTail (C : Set P) (h : ℝ) : Set P := C ∩ {z | z.1<h}
def zeroHull (C : Set P) : Set P := convexHull ℝ (C ∪ -C)

theorem zeroHull_symm (C : Set P) : -zeroHull C=zeroHull C := by
  unfold zeroHull
  rw [← convexHull_neg]
  congr 1
  ext z
  change (-z∈C ∨ -(-z)∈C) ↔ (z∈C ∨ -z∈C)
  simp [or_comm]

theorem zeroHull_join_recover (C : Set P) (hv : Convex ℝ C) (hn : C.Nonempty)
    (z : P) (hz : z∈zeroHull C) :
    ∃ u∈C,∃ v∈C,∃ a b : ℝ,0≤a ∧ 0≤b ∧ a+b=1 ∧
      z.1=a*u.1-b*v.1 ∧ z.2=a*u.2-b*v.2 := by
  unfold zeroHull at hz
  rw [hv.convexHull_union hv.neg hn hn.neg] at hz
  obtain ⟨u,hu,w,hw,a,b,ha,hb,hab,he⟩ := mem_convexJoin.mp hz
  let v := -w
  have hvm : v∈C := hw
  have hvw : w=-v := by simp [v]
  rw [hvw] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change a*u.1+b*(-v.1)=z.1 at h₁
  change a*u.2+b*(-v.2)=z.2 at h₂
  exact ⟨u,hu,v,hvm,a,b,ha,hb,hab,by linarith,by linarith⟩

theorem vertical_segment_mem (C : Set P) (hv : Convex ℝ C)
    (x l u y : ℝ) (hl : (x,l)∈C) (hu : (x,u)∈C) (hlo : l≤y) (hhi : y≤u) :
    (x,y)∈C := by
  by_cases he : l=u
  · have e : y=l := by linarith
    simpa [e] using hl
  have hd : 0<u-l := by have h : l≤u := hlo.trans hhi; exact sub_pos.mpr (lt_of_le_of_ne h he)
  let a := (y-l)/(u-l)
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr hlo) hd.le
  have ha₁ : a≤1 := (div_le_one hd).mpr (by linarith)
  have hmul : a*(u-l)=y-l := by unfold a; exact div_mul_cancel₀ _ (ne_of_gt hd)
  have h := hv hu hl ha (sub_nonneg.mpr ha₁) (show a+(1-a)=1 by ring)
  have e : a • ((x,u):P)+(1-a) • ((x,l):P)=(x,y) := by
    apply Prod.ext
    · change a*x+(1-a)*x=x; ring
    · change a*u+(1-a)*l=y; nlinarith only [hmul]
  rwa [e] at h

/-- Above the retained equal-height pair the original convex
membership is recovered, not merely an upper bound on a slice.
Both longitudinal extremes are actual members of the original
body at the same transverse coordinate. -/
theorem zeroHull_right_recovery (C : Set P) (hv : Convex ℝ C) (h U : ℝ)
    (hh : 0<h) (_hU : 0<U)
    (hp : (h,U)∈C) (hq : (h,-U)∈C)
    (hside : ∀ z∈C,0≤z.1) (hstrip : ∀ z∈C,-U≤z.2 ∧ z.2≤U)
    (z : P) (hz : z∈zeroHull C) (hzh : h<z.1) : z∈C := by
  obtain ⟨u,hu,v,hv',a,b,ha,hb,hab,hx,hy⟩ := zeroHull_join_recover C hv ⟨_,hp⟩ z hz
  have huz : z.1≤u.1 := by
    nlinarith only [hx,mul_nonneg hb (hside u hu),mul_nonneg hb (hside v hv'),congrArg (fun r : ℝ=>r*u.1) hab]
  have hden : 0<u.1-h := by linarith
  let s := (z.1-h)/(u.1-h)
  have hs : 0≤s := div_nonneg (by linarith) hden.le
  have hmul : s*(u.1-h)=z.1-h := by unfold s; exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hsa : s≤a := by
    apply le_of_mul_le_mul_right _ hden
    rw [hmul]
    nlinarith only [hx,congrArg (fun r : ℝ=>r*h) hab,mul_nonneg hb hh.le,mul_nonneg hb (hside v hv')]
  have hs₁ : s≤1 := by linarith
  let w := s • u+(1-s) • ((h,U):P)
  let l := s • u+(1-s) • ((h,-U):P)
  have hw : w∈C := hv hu hp hs (sub_nonneg.mpr hs₁) (show s+(1-s)=1 by ring)
  have hl : l∈C := hv hu hq hs (sub_nonneg.mpr hs₁) (show s+(1-s)=1 by ring)
  have hwx : w.1=z.1 := by change s*u.1+(1-s)*h=z.1; nlinarith only [hmul]
  have hlx : l.1=z.1 := by change s*u.1+(1-s)*h=z.1; nlinarith only [hmul]
  have hwy : z.2≤w.2 := by
    change z.2≤s*u.2+(1-s)*U
    nlinarith only [hy,congrArg (fun r : ℝ=>r*U) hab,
      mul_nonneg hb (show 0≤v.2+U by linarith [(hstrip v hv').1]),
      mul_nonneg (sub_nonneg.mpr hsa) (sub_nonneg.mpr (hstrip u hu).2)]
  have hly : l.2≤z.2 := by
    change s*u.2+(1-s)*(-U)≤z.2
    nlinarith only [hy,congrArg (fun r : ℝ=>r*U) hab,
      mul_nonneg hb (sub_nonneg.mpr (hstrip v hv').2),
      mul_nonneg (sub_nonneg.mpr hsa) (show 0≤u.2+U by linarith [(hstrip u hu).1])]
  have hw' : (z.1,w.2)∈C := (Prod.ext hwx rfl : w=(z.1,w.2)) ▸ hw
  have hl' : (z.1,l.2)∈C := (Prod.ext hlx rfl : l=(z.1,l.2)) ▸ hl
  exact vertical_segment_mem C hv z.1 l.2 w.2 z.2 hl' hw' hly hwy

/-- Exact geometry of the reflected hull at a balanced left
anchor: the center is an actual full rectangle; both tails are
the original retained body portions, with reflection on the left. -/
theorem zeroHull_exact (C : Set P) (hv : Convex ℝ C) (h U : ℝ)
    (hh : 0<h) (hU : 0<U) (hp : (h,U)∈C) (hq : (h,-U)∈C)
    (hside : ∀ z∈C,0≤z.1) (hstrip : ∀ z∈C,-U≤z.2 ∧ z.2≤U) :
    zeroHull C=coreRect h U ∪ rightTail C h ∪ -(rightTail C h) := by
  apply Set.Subset.antisymm
  · intro z hz
    by_cases hpos : h<z.1
    · exact Or.inl (Or.inr ⟨zeroHull_right_recovery C hv h U hh hU hp hq hside hstrip z hz hpos,hpos⟩)
    by_cases hneg : z.1< -h
    · have hzneg : -z∈zeroHull C := by rw [← zeroHull_symm C]; simpa using hz
      have hn : h<(-z).1 := by change h< -z.1; linarith
      exact Or.inr (show -z∈rightTail C h from ⟨zeroHull_right_recovery C hv h U hh hU hp hq hside hstrip (-z) hzneg hn,hn⟩)
    · obtain ⟨u,hu,v,hv',a,b,ha,hb,hab,hx,hy⟩ := zeroHull_join_recover C hv ⟨_,hp⟩ z hz
      have h₁ : -U≤z.2 := by
        have hu0 : 0≤u.2+U := by linarith [(hstrip u hu).1]
        nlinarith only [hy,congrArg (fun r : ℝ=>r*U) hab,mul_nonneg ha hu0,mul_nonneg hb (sub_nonneg.mpr (hstrip v hv').2)]
      have h₂ : z.2≤U := by
        have hv0 : 0≤v.2+U := by linarith [(hstrip v hv').1]
        nlinarith only [hy,congrArg (fun r : ℝ=>r*U) hab,mul_nonneg ha (sub_nonneg.mpr (hstrip u hu).2),mul_nonneg hb hv0]
      exact Or.inl (Or.inl ⟨⟨by linarith,by linarith⟩,⟨h₁,h₂⟩⟩)
  · intro z hz
    rcases hz with (hz|hz)|hz
    · obtain ⟨hx,hy⟩ := hz
      have hCpos : (h,z.2)∈C := vertical_segment_mem C hv h (-U) U z.2 hq hp hy.1 hy.2
      have hCneg : (h,-z.2)∈C := vertical_segment_mem C hv h (-U) U (-z.2) hq hp (by linarith [hy.2]) (by linarith [hy.1])
      have hP : (h,z.2)∈zeroHull C := subset_convexHull ℝ _ (Or.inl hCpos)
      have hQ : (-h,z.2)∈zeroHull C := by
        apply subset_convexHull ℝ _
        apply Or.inr
        change -((-h,z.2):P)∈C
        simpa using hCneg
      let a := (z.1+h)/(2*h)
      have hd : 0<2*h := by positivity
      have ha : 0≤a := div_nonneg (by linarith [hx.1]) hd.le
      have ha₁ : a≤1 := (div_le_one hd).mpr (by linarith [hx.2])
      have haD : a*(2*h)=z.1+h := by unfold a; exact div_mul_cancel₀ _ (ne_of_gt hd)
      have he := (convex_convexHull ℝ (C∪ -C)) hP hQ ha (sub_nonneg.mpr ha₁) (show a+(1-a)=1 by ring)
      have eq : a • ((h,z.2):P)+(1-a) • ((-h,z.2):P)=z := by
        apply Prod.ext
        · change a*h+(1-a)*(-h)=z.1; nlinarith only [haD]
        · change a*z.2+(1-a)*z.2=z.2; ring
      rwa [eq] at he
    · exact subset_convexHull ℝ _ (Or.inl hz.1)
    · apply subset_convexHull ℝ _
      exact Or.inr (show -z∈C from (show -z∈rightTail C h from hz).1)

theorem rightTail_measurable (C : Set P) (hc : IsCompact C) (h : ℝ) :
    MeasurableSet (rightTail C h) := hc.isClosed.measurableSet.inter (continuous_fst.measurable measurableSet_Ioi)

theorem zeroHull_volume (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (h U : ℝ)
    (hh : 0<h) (hU : 0<U) (hp : (h,U)∈C) (hq : (h,-U)∈C)
    (hside : ∀ z∈C,0≤z.1) (hstrip : ∀ z∈C,-U≤z.2 ∧ z.2≤U) :
    volume (zeroHull C)=ENNReal.ofReal (4*h*U)+2*volume (rightTail C h) := by
  let T := rightTail C h
  let B := coreRect h U
  have hT : MeasurableSet T := rightTail_measurable C hc h
  have hNT : MeasurableSet (-T) := measurable_neg hT
  have hBT : Disjoint B T := by
    apply Set.disjoint_left.mpr
    intro z hz ht
    have e : z.1≤h := hz.1.2
    exact (not_lt_of_ge e) ht.2
  have hBTN : Disjoint (B∪T) (-T) := by
    apply Set.disjoint_left.mpr
    intro z hz hn
    have hh' : h<(-z).1 := (show -z∈T from hn).2
    change h< -z.1 at hh'
    rcases hz with hz|hz
    · have e : -h≤z.1 := hz.1.1
      linarith
    · have e : h<z.1 := hz.2
      linarith
  have hneg : volume (-T)=volume T := by
    let _ : Measure.IsAddHaarMeasure (volume : Measure P) := by
      change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)); infer_instance
    change volume ((fun z : P=>-z) ⁻¹' T)=volume T
    exact (Measure.measurePreserving_neg (volume : Measure P)).measure_preimage hT.nullMeasurableSet
  have hBvol : volume B=ENNReal.ofReal (4*h*U) := by
    unfold B coreRect
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith : 0≤h-(-h))]
    congr 1
    ring
  rw [zeroHull_exact C hv h U hh hU hp hq hside hstrip]
  change volume (B∪T∪ -T)=_
  rw [measure_union hBTN hNT,measure_union hBT hT,hneg,hBvol]
  rw [two_mul,add_assoc]

theorem zeroHull_real_area (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C) (h U : ℝ)
    (hh : 0<h) (hU : 0<U) (hp : (h,U)∈C) (hq : (h,-U)∈C)
    (hside : ∀ z∈C,0≤z.1) (hstrip : ∀ z∈C,-U≤z.2 ∧ z.2≤U) :
    (volume (hullAt C 0)).toReal=4*h*U+2*(volume (rightTail C h)).toReal := by
  have hT : volume (rightTail C h)≠∞ := ne_of_lt ((measure_mono inter_subset_left).trans_lt hc.measure_lt_top)
  have he : hullAt C 0=zeroHull C := by
    unfold hullAt zeroHull
    simp
  rw [he,zeroHull_volume C hc hv h U hh hU hp hq hside hstrip,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hT),
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul]
  norm_num

/-- The other actual boundary anchor is handled by reversing only
the transverse coordinate, preserving volume and all original
longitudinal fibers. -/
theorem far_anchor_real_area (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (R h U : ℝ) (_hh : 0<h) (hR : h<R) (hU : 0<U)
    (hp : (h,U)∈C) (hq : (h,-U)∈C)
    (_hside : ∀ z∈C,0≤z.1) (hcap : ∀ z∈C,z.1≤R)
    (hstrip : ∀ z∈C,-U≤z.2 ∧ z.2≤U) :
    (volume (hullAt C (R,0))).toReal=4*(R-h)*U+2*(volume (leftTail C h)).toReal := by
  let u : P := (-1,0)
  let v : P := (0,1)
  have hd : u.1*v.2-u.2*v.1≠0 := by norm_num [u,v]
  let f := diagonalPlacement (R,0) u v hd
  have hf (z : P) : f z=(R-z.1,z.2) := by
    unfold f; rw [diagonalPlacement_formula]
    apply Prod.ext <;> simp [u,v,smul_eq_mul,sub_eq_add_neg]
  have hff (z : P) : f (f z)=z := by rw [hf,hf]; apply Prod.ext <;> simp
  have hMP : MeasurePreserving (f : P→P) volume volume := by
    have he : (f:P→P)=Prod.map (fun x : ℝ=>R-x) id := funext hf
    rw [he,Measure.volume_eq_prod]
    exact (volume.measurePreserving_sub_left R).prod (MeasurePreserving.id volume)
  let D := f '' C
  have hDc : IsCompact D := hc.image (affine_continuous f)
  have hDv : Convex ℝ D := hv.affine_image f.toAffineMap
  have hmem (z : P) (hz : z∈D) : f z∈C := by
    obtain ⟨y,hy,rfl⟩ := hz; simpa [hff] using hy
  have hDside (z : P) (hz : z∈D) : 0≤z.1 := by
    have he := hcap _ (hmem z hz); rw [hf] at he; change R-z.1≤R at he; linarith
  have hDstrip (z : P) (hz : z∈D) : -U≤z.2 ∧ z.2≤U := by
    have e := hstrip _ (hmem z hz); rwa [hf] at e
  have hpD : (R-h,U)∈D := ⟨(h,U),hp,hf _⟩
  have hqD : (R-h,-U)∈D := ⟨(h,-U),hq,hf _⟩
  have ha := zeroHull_real_area D hDc hDv (R-h) U (sub_pos.mpr hR) hU hpD hqD hDside hDstrip
  have hfA : f (R,0)=0 := by rw [hf]; simp
  have he := affine_hullAt f C (R,0)
  rw [hfA] at he
  change f '' hullAt C (R,0)=hullAt D 0 at he
  have hpre : hullAt C (R,0)=f ⁻¹' hullAt D 0 := by
    rw [← he]
    ext z
    constructor
    · exact fun hz=>⟨z,hz,rfl⟩
    · rintro ⟨w,hw,hfw⟩
      exact f.injective hfw ▸ hw
  have hDmeas : MeasurableSet (hullAt D 0) := by
    have hEq : hullAt D 0=zeroHull D := by unfold hullAt zeroHull; simp
    rw [hEq]
    rw [zeroHull_exact D hDv (R-h) U (sub_pos.mpr hR) hU hpD hqD hDside hDstrip]
    have hT := rightTail_measurable D hDc (R-h)
    exact ((measurableSet_Icc.prod measurableSet_Icc).union hT).union (measurable_neg hT)
  have hVol : volume (hullAt C (R,0))=volume (hullAt D 0) := by
    rw [hpre]
    exact hMP.measure_preimage hDmeas.nullMeasurableSet
  have hLmeas : MeasurableSet (leftTail C h) :=
    hc.isClosed.measurableSet.inter (continuous_fst.measurable measurableSet_Iio)
  have hTail : rightTail D (R-h)=f ⁻¹' leftTail C h := by
    ext z
    constructor
    · rintro ⟨hz,hz₁⟩
      refine ⟨hmem z hz,?_⟩
      change R-h<z.1 at hz₁
      rw [hf]; change R-z.1<h; linarith
    · rintro ⟨hz,hz₁⟩
      refine ⟨⟨f z,hz,hff z⟩,?_⟩
      rw [hf] at hz₁; change R-z.1<h at hz₁; change R-h<z.1; linarith
  rw [hVol]
  rw [hTail,hMP.measure_preimage hLmeas.nullMeasurableSet] at ha
  exact ha

/-- The equal reflected areas at the two original corresponding
anchors impose an exact balance of the two missing strip areas. -/
theorem equal_area_width_deficit (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (R h U : ℝ) (hh : 0<h) (hR : h<R) (hU : 0<U)
    (hp : (h,U)∈C) (hq : (h,-U)∈C)
    (hside : ∀ z∈C,0≤z.1) (hcap : ∀ z∈C,z.1≤R)
    (hstrip : ∀ z∈C,-U≤z.2 ∧ z.2≤U)
    (harea : volume (hullAt C 0)=volume (hullAt C (R,0))) :
    2*U*h-(volume (leftTail C h)).toReal=
      2*U*(R-h)-(volume (rightTail C h)).toReal := by
  have hl := zeroHull_real_area C hc hv h U hh hU hp hq hside hstrip
  have hr := far_anchor_real_area C hc hv R h U hh hR hU hp hq hside hcap hstrip
  have e := congrArg ENNReal.toReal harea
  nlinarith only [hl,hr,e]

/-- The actual paired support direction supplies the shear chart
for the deficit identity. It transports original corresponding
anchors, preserves each original transverse fiber's area, and
does not replace the original body. -/
theorem paired_area_deficit (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (R : ℝ) (p q : P) (hp : p∈C) (hq : q∈C) (hp₁ : 0<p.1)
    (he : p.1=q.1) (hsep : q.2<p.2) (hR : p.1<R)
    (hside : ∀ z∈C,0≤z.1) (hcap : ∀ z∈C,z.1≤R)
    (hs : pairSupports C p q) (t : ℝ) (ht : 0≤t) (ht' : t≤1)
    (harea : volume (hullAt C (0,t))=
      volume (hullAt C (R,t+(slopeNumerator t p q/spanHeight p q)*R))) :
    (p.2-q.2)*p.1-(volume (leftTail C p.1)).toReal=
      (p.2-q.2)*(R-p.1)-(volume (rightTail C p.1)).toReal := by
  let h := p.1
  let U := (p.2-q.2)/2
  have hU : 0<U := by unfold U; linarith
  have hD : 0<spanHeight p q := by unfold spanHeight; linarith
  let k := slopeNumerator t p q/spanHeight p q
  have hk : k*spanHeight p q=slopeNumerator t p q := by unfold k; exact div_mul_cancel₀ _ (ne_of_gt hD)
  have hkH : k*h=(p.2+q.2)/2-t := by
    unfold spanHeight slopeNumerator at hk
    change k*p.1=_
    rw [← he] at hk
    nlinarith only [hk]
  let u : P := (1,k)
  let v : P := (0,1)
  have hdet : u.1*v.2-u.2*v.1≠0 := by norm_num [u,v]
  let f := diagonalPlacement (0,t) u v hdet
  have hf (z : P) : f z=(z.1,t+k*z.1+z.2) := by
    unfold f; rw [diagonalPlacement_formula]
    apply Prod.ext <;> simp [u,v,smul_eq_mul]; ring
  have hMP : MeasurePreserving (f:P→P) volume volume := by
    have hfun : (f:P→P)=fun z : P=>(id z.1,t+k*z.1+z.2) := funext hf
    rw [hfun,Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun x y : ℝ=>t+k*x+y) (by fun_prop) (Filter.Eventually.of_forall (fun x=>(measurePreserving_add_left volume (t+k*x)).map_eq))
  let D := f.symm '' C
  have hDc : IsCompact D := hc.image (affine_continuous f.symm)
  have hDv : Convex ℝ D := hv.affine_image f.symm.toAffineMap
  have hmem (z : P) : z∈D ↔ f z∈C := by
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro hz; exact ⟨f z,hz,f.symm_apply_apply z⟩
  have hDside (z : P) (hz : z∈D) : 0≤z.1 := by
    have e := hside _ ((hmem z).mp hz); rw [hf] at e; exact e
  have hDcap (z : P) (hz : z∈D) : z.1≤R := by
    have e := hcap _ ((hmem z).mp hz); rw [hf] at e; exact e
  have hfP : f (h,U)=p := by
    rw [hf]
    apply Prod.ext
    · rfl
    · change t+k*h+U=p.2
      rw [hkH]; unfold U; ring
  have hfQ : f (h,-U)=q := by
    rw [hf]
    apply Prod.ext
    · exact he
    · change t+k*h-U=q.2
      rw [hkH]; unfold U; ring
  have hpD : (h,U)∈D := (hmem _).mpr (by rw [hfP]; exact hp)
  have hqD : (h,-U)∈D := (hmem _).mpr (by rw [hfQ]; exact hq)
  have hDstrip (z : P) (hz : z∈D) : -U≤z.2 ∧ z.2≤U := by
    have hB := pair_supports_all_parameters C p q hs t ht ht' (f z) ((hmem z).mp hz)
    have hr (z : P) : supportRead t p q (f z)=spanHeight p q*(t+z.2) := by
      rw [hf]; unfold supportRead
      change spanHeight p q*(t+k*z.1+z.2)-slopeNumerator t p q*z.1=_
      nlinarith only [congrArg (fun x : ℝ=>x*z.1) hk]
    have hUeq : upperNumerator t p q=spanHeight p q*(t+U) := by
      unfold upperNumerator spanHeight U
      rw [← he]; ring
    rw [hr,hUeq] at hB
    constructor
    · apply le_of_mul_le_mul_left _ hD
      nlinarith only [hB.1]
    · apply le_of_mul_le_mul_left _ hD
      nlinarith only [hB.2]
  have hfA : f 0=(0,t) := by rw [hf]; simp
  have hfB : f (R,0)=(R,t+k*R) := by rw [hf]; simp
  have h0vol : volume (hullAt D 0)=ENNReal.ofReal |LinearMap.det f.symm.linear.toLinearMap| * volume (hullAt C (0,t)) := by
    have e := affine_hullAt f.symm C (f 0)
    rw [f.symm_apply_apply,hfA] at e
    change f.symm '' hullAt C (0,t)=hullAt D 0 at e
    rw [← e,affine_volume]
  have hRvol : volume (hullAt D (R,0))=ENNReal.ofReal |LinearMap.det f.symm.linear.toLinearMap| * volume (hullAt C (R,t+k*R)) := by
    have e := affine_hullAt f.symm C (f (R,0))
    rw [f.symm_apply_apply,hfB] at e
    change f.symm '' hullAt C (R,t+k*R)=hullAt D (R,0) at e
    rw [← e,affine_volume]
  have hEq : volume (hullAt D 0)=volume (hullAt D (R,0)) := by
    rw [h0vol,hRvol]
    exact congrArg (fun x : ℝ≥0∞=>ENNReal.ofReal |LinearMap.det f.symm.linear.toLinearMap| * x) harea
  have hL : leftTail D h=f ⁻¹' leftTail C h := by
    ext z
    change (z∈D ∧ z.1<h) ↔ (f z∈C ∧ (f z).1<h)
    rw [hmem,hf]
  have hT : rightTail D h=f ⁻¹' rightTail C h := by
    ext z
    change (z∈D ∧ h<z.1) ↔ (f z∈C ∧ h<(f z).1)
    rw [hmem,hf]
  have hLm : MeasurableSet (leftTail C h) := hc.isClosed.measurableSet.inter (continuous_fst.measurable measurableSet_Iio)
  have hTm := rightTail_measurable C hc h
  have e := equal_area_width_deficit D hDc hDv R h U hp₁ hR hU hpD hqD hDside hDcap hDstrip hEq
  rw [hL,hT,hMP.measure_preimage hLm.nullMeasurableSet,hMP.measure_preimage hTm.nullMeasurableSet] at e
  unfold U h at e
  linarith only [e]

#print axioms zeroHull_symm
#print axioms zeroHull_join_recover
#print axioms vertical_segment_mem
#print axioms zeroHull_right_recovery
#print axioms zeroHull_exact
#print axioms zeroHull_volume
#print axioms zeroHull_real_area
#print axioms far_anchor_real_area
#print axioms equal_area_width_deficit
#print axioms paired_area_deficit
end WidthDeficitBalance
