import PolygonFrontierCertificate

open Set
open scoped BigOperators
namespace PolygonHullRecovery
abbrev P := Fin 2 → ℝ
open PolygonFanArea (det)
open PolygonFrontierCertificate (side side_combo negative_witness)

theorem side_reverse (A B z : P) : side B A z = -side A B z := by
  simp [side,det]
  ring

theorem side_hull_nonneg {ι : Type*} (p : ι → P) (A B : P)
    (h : ∀ i, 0 ≤ side A B (p i)) :
    convexHull ℝ (range p) ⊆ {z | 0 ≤ side A B z} := by
  apply convexHull_min
  · rintro _ ⟨i,rfl⟩
    exact h i
  · intro x hx y hy a b ha hb hab
    change 0 ≤ side A B (a • x+b • y)
    rw [side_combo _ _ _ _ _ _ hab]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- The finite hull has nonempty interior, so no nondegenerate line
contains every original vertex. -/
theorem exists_off_line {ι : Type*} (p : ι → P) (A B : P)
    (hne : A ≠ B) (h0 : 0 ∈ interior (convexHull ℝ (range p))) :
    ∃ i, side A B (p i) ≠ 0 := by
  by_contra! h
  have h1 := side_hull_nonneg p A B (fun i => (h i).ge)
  have h2 := side_hull_nonneg p B A (fun i => by rw [side_reverse,h i,neg_zero])
  have hz1 : 0 ≤ side A B 0 := h1 (interior_subset h0)
  have hz2 : 0 ≤ side B A 0 := h2 (interior_subset h0)
  rw [side_reverse] at hz2
  have hz : side A B 0=0 := by linarith
  exact negative_witness A B 0 hne hz (interior_mono h1 h0)

/-- Rotate a supporting functional until the first finite contact.
The same original maximizer remains, with an additional distinct label
having positive tilt reading. Zero initial gap is allowed. -/
theorem first_contact {ι : Type*} [Fintype ι]
    (f g : ι → ℝ) (q : ι) (hf : ∀ j, f j ≤ f q)
    (hg : ∃ j, 0 < g j) :
    ∃ τ : ℝ, ∃ r : ι, 0 ≤ τ ∧ 0 < g r ∧
      f r + τ*g r = f q ∧ ∀ j, f j+τ*g j ≤ f q := by
  classical
  let S : Finset ι := Finset.univ.filter (fun j => 0 < g j)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hg
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let ratio := fun i => (f q-f i)/(g i)
  obtain ⟨r,hr,hmin⟩ := S.exists_min_image ratio hs
  have hgr : 0 < g r := (Finset.mem_filter.mp hr).2
  have hτ : 0 ≤ ratio r := div_nonneg (sub_nonneg.mpr (hf r)) hgr.le
  refine ⟨ratio r,r,hτ,hgr,?_,?_⟩
  · dsimp [ratio]
    rw [div_mul_cancel₀ _ (ne_of_gt hgr)]
    ring
  · intro j
    by_cases hgj : 0 < g j
    · have hm := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgj⟩)
      change ratio r ≤ (f q-f j)/g j at hm
      linarith [(le_div_iff₀ hgj).mp hm]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hτ (le_of_not_gt hgj),hf j]

def lin (n z : P) : ℝ := n 0*z 0+n 1*z 1

theorem functional_coordinates (f : StrongDual ℝ P) (z : P) :
    f z = f (![1,0] : P)*z 0 + f (![0,1] : P)*z 1 := by
  have hz : z = z 0 • (![1,0] : P)+z 1 • (![0,1] : P) := by
    funext i; fin_cases i <;> simp
  conv_lhs => rw [hz]
  rw [map_add,map_smul,map_smul]
  simp [smul_eq_mul]
  ring

theorem det_lin_identity (d a z n : P) :
    det d a * lin n z = det z a * lin n d + det d z * lin n a := by
  unfold det lin
  ring

theorem determinant_nonzero (d a n : P) (hd : d ≠ 0)
    (hzero : lin n d=0) (hpos : 0 < lin n a) :
    det d a ≠ 0 := by
  intro h
  have hdet (z : P) : det d z=0 := by
    have he := det_lin_identity d a z n
    rw [h,hzero,zero_mul,mul_zero,zero_add] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (ne_of_gt hpos)
  have h0 := hdet (![0,1] : P)
  have h1 := hdet (![1,0] : P)
  simp [det] at h0 h1
  apply hd
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- A separating functional that is constant on two distinct labels
gives one of the two directed sides through them. -/
theorem side_from_functional (q r x n : P) (hne : q ≠ r)
    (hzero : lin n (r-q)=0) (hpos : 0 < lin n (x-q))
    (s : Set P) (hneg : ∀ z ∈ s, lin n (z-q) ≤ 0) :
    (side q r x < 0 ∧ ∀ z ∈ s, 0 ≤ side q r z) ∨
    (side r q x < 0 ∧ ∀ z ∈ s, 0 ≤ side r q z) := by
  let d := r-q
  let a := x-q
  have hd : d≠0 := sub_ne_zero.mpr (Ne.symm hne)
  have hn := determinant_nonzero d a n hd hzero hpos
  rcases lt_or_gt_of_ne hn with hn | hn
  · left
    refine ⟨hn,?_⟩
    intro z hz
    have H := det_lin_identity d a (z-q) n
    rw [hzero,mul_zero,zero_add] at H
    have hp : 0 ≤ det d a * lin n (z-q) :=
      mul_nonneg_of_nonpos_of_nonpos hn.le (hneg z hz)
    rw [H] at hp
    exact nonneg_of_mul_nonneg_left hp hpos
  · right
    refine ⟨?_,?_⟩
    · rw [side_reverse]; exact neg_neg_of_pos hn
    · intro z hz
      have H := det_lin_identity d a (z-q) n
      rw [hzero,mul_zero,zero_add] at H
      have hp : det d a * lin n (z-q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hn.le (hneg z hz)
      rw [H] at hp
      rw [side_reverse]
      exact neg_nonneg.mpr (nonpos_of_mul_nonpos_left hp hpos)

-- A common separating functional is kept fixed on the displacement
-- from the original maximizer to the exterior point during the tilt.
theorem tilted_coordinate (f : StrongDual ℝ P) (q x z : P) (τ ε : ℝ) :
    let n : P := ![f (![1,0] : P)-τ*ε*(x 1-q 1),
                   f (![0,1] : P)+τ*ε*(x 0-q 0)]
    lin n (z-q) = f z-f q+τ*(ε*side q x z) := by
  dsimp
  rw [functional_coordinates f z,functional_coordinates f q]
  simp only [lin,side,det,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Pi.sub_apply]
  ring

/-- A point outside a finite full-dimensional hull violates an actual
supporting side through two distinct original points. This does not
assume a preselected cyclic order or a halfplane representation. -/
theorem exterior_side {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → P)
    (h0 : 0 ∈ interior (convexHull ℝ (range p))) (x : P)
    (hx : x ∉ convexHull ℝ (range p)) :
    ∃ i j, p i ≠ p j ∧ side (p i) (p j) x < 0 ∧
      ∀ k, 0 ≤ side (p i) (p j) (p k) := by
  classical
  let K := convexHull ℝ (range p)
  have hk : IsCompact K := (finite_range p).isCompact_convexHull ℝ
  obtain ⟨f,u,hf,hx'⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range p)) hk.isClosed hx
  obtain ⟨q,_,hq⟩ := Finset.univ.exists_max_image (fun j => f (p j)) Finset.univ_nonempty
  have hmax : ∀ j, f (p j) ≤ f (p q) := fun j => hq j (Finset.mem_univ _)
  have hgap : f (p q) < f x := (hf _ (subset_convexHull ℝ _ (mem_range_self q))).trans hx'
  have hqx : p q ≠ x := by intro H; rw [H] at hgap; exact (lt_irrefl _ hgap)
  obtain ⟨k,hk'⟩ := exists_off_line p (p q) x hqx h0
  let ε : ℝ := if 0 < side (p q) x (p k) then 1 else -1
  let g : ι → ℝ := fun j => ε*side (p q) x (p j)
  have hg : 0 < g k := by
    dsimp [g,ε]
    split <;> rename_i h
    · simpa using h
    · simp
      exact lt_of_le_of_ne (le_of_not_gt h) hk'
  obtain ⟨τ,r,_,hrpos,hr,hall⟩ := first_contact (fun j => f (p j)) g q hmax ⟨k,hg⟩
  have hqr : p q ≠ p r := by
    intro H
    have hg0 : g r=0 := by simp [g,← H,PolygonFrontierCertificate.side_left]
    linarith
  let n : P := ![f (![1,0] : P)-τ*ε*(x 1-(p q) 1),
                   f (![0,1] : P)+τ*ε*(x 0-(p q) 0)]
  have hform (z : P) : lin n (z-p q) =
      f z-f (p q)+τ*(ε*side (p q) x z) :=
    tilted_coordinate f (p q) x z τ ε
  have hzero : lin n (p r-p q)=0 := by rw [hform]; change f (p r)+τ*g r=f (p q) at hr; linarith [hr]
  have hpos : 0 < lin n (x-p q) := by
    rw [hform,PolygonFrontierCertificate.side_right]
    simpa using sub_pos.mpr hgap
  have hneg (z : P) (hz : z ∈ range p) : lin n (z-p q) ≤ 0 := by
    obtain ⟨j,rfl⟩ := hz
    rw [hform]
    have hh := hall j
    change f (p j)+τ*g j ≤ f (p q) at hh
    linarith [hh]
  rcases side_from_functional (p q) (p r) x n hqr hzero hpos (range p) hneg with h | h
  · exact ⟨q,r,hqr,h.1,fun j => h.2 _ (mem_range_self j)⟩
  · exact ⟨r,q,Ne.symm hqr,h.1,fun j => h.2 _ (mem_range_self j)⟩

def allSupporting {ι : Type*} (p : ι → P) : Set P :=
  {x | ∀ i j, p i ≠ p j → (∀ k, 0 ≤ side (p i) (p j) (p k)) →
    0 ≤ side (p i) (p j) x}

theorem exact_all_supporting {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → P)
    (h0 : 0 ∈ interior (convexHull ℝ (range p))) :
    convexHull ℝ (range p) = allSupporting p := by
  apply Subset.antisymm
  · intro x hx i j _ h
    exact side_hull_nonneg p (p i) (p j) h hx
  · intro x hx
    by_contra hn
    obtain ⟨i,j,hne,hbad,hside⟩ := exterior_side p h0 x hn
    exact (not_lt_of_ge (hx i j hne hside)) hbad

theorem lin_self_pos (d : P) (hd : d≠0) : 0 < lin d d := by
  unfold lin
  by_contra! hn
  have h0 : d 0=0 := by nlinarith [sq_nonneg (d 0),sq_nonneg (d 1)]
  have h1 : d 1=0 := by nlinarith [sq_nonneg (d 0),sq_nonneg (d 1)]
  apply hd
  funext i; fin_cases i
  · exact h0
  · exact h1

noncomputable def parameter (A B z : P) : ℝ :=
  lin (B-A) (z-A) / lin (B-A) (B-A)

theorem parameter_recover (A B z : P) (hne : A ≠ B)
    (hz : side A B z=0) :
    z = A+parameter A B z • (B-A) := by
  let d := B-A
  let u := z-A
  have hd : d≠0 := sub_ne_zero.mpr (Ne.symm hne)
  have hp := lin_self_pos d hd
  have hdet : det d u=0 := hz
  have he0 : lin d d * u 0 = lin d u * d 0 := by
    unfold lin det at *
    linear_combination -(d 1)*hdet
  have he1 : lin d d * u 1 = lin d u * d 1 := by
    unfold lin det at *
    linear_combination d 0*hdet
  have ht : parameter A B z * lin d d=lin d u := div_mul_cancel₀ _ (ne_of_gt hp)
  have hu : u=parameter A B z • d := by
    funext i
    fin_cases i
    · change u 0 = parameter A B z*d 0
      apply (mul_left_cancel₀ (ne_of_gt hp))
      linear_combination he0 - d 0*ht
    · change u 1 = parameter A B z*d 1
      apply (mul_left_cancel₀ (ne_of_gt hp))
      linear_combination he1 - d 1*ht
  change z-A = parameter A B z • (B-A) at hu
  rw [← hu]
  abel

theorem parameter_left (A B : P) : parameter A B A=0 := by
  simp [parameter,lin]

theorem parameter_right (A B : P) (hne : A≠B) : parameter A B B=1 := by
  unfold parameter
  exact div_self (ne_of_gt (lin_self_pos _ (sub_ne_zero.mpr (Ne.symm hne))))

theorem side_scaling (A B a b z : P) (α β : ℝ)
    (ha : a=A+α • (B-A)) (hb : b=A+β • (B-A)) :
    side a b z = (β-α)*side A B z := by
  rw [ha,hb]
  simp [side,det]
  ring

/-- Extend any supporting pair to extremal original labels on precisely
the same line. The oriented side reading is multiplied by a positive
factor; no exterior witness is lost in this recovery. -/
theorem maximal_pair {ι : Type*} [Fintype ι] (p : ι → P) (i j : ι)
    (hne : p i ≠ p j) (hs : ∀ k, 0 ≤ side (p i) (p j) (p k)) :
    ∃ a b : ι, p a ≠ p b ∧
      (∀ k, 0 ≤ side (p a) (p b) (p k)) ∧
      (∀ k, side (p a) (p b) (p k)=0 → p k ∈ segment ℝ (p a) (p b)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ z, side (p a) (p b) z=c*side (p i) (p j) z := by
  classical
  let S : Finset ι := Finset.univ.filter (fun k => side (p i) (p j) (p k)=0)
  let t := fun k => parameter (p i) (p j) (p k)
  have hi : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,PolygonFrontierCertificate.side_left _ _⟩
  have hj : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,PolygonFrontierCertificate.side_right _ _⟩
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image t ⟨i,hi⟩
  obtain ⟨b,hb,hmax⟩ := S.exists_max_image t ⟨i,hi⟩
  have hta : t a ≤ 0 := by simpa [t,parameter_left] using hmin i hi
  have htb : 1 ≤ t b := by simpa [t,parameter_right _ _ hne] using hmax j hj
  have hpos : 0 < t b-t a := by linarith
  have hza := (Finset.mem_filter.mp ha).2
  have hzb := (Finset.mem_filter.mp hb).2
  have hra := parameter_recover _ _ _ hne hza
  have hrb := parameter_recover _ _ _ hne hzb
  have scale (z : P) : side (p a) (p b) z=(t b-t a)*side (p i) (p j) z :=
    side_scaling _ _ _ _ _ _ _ hra hrb
  have hn : p a ≠ p b := by
    intro H
    have hh : t a=t b := by simp [t,H]
    linarith
  refine ⟨a,b,hn,fun k => by rw [scale]; exact mul_nonneg hpos.le (hs k),?_,
    t b-t a,hpos,scale⟩
  intro k hk
  rw [scale] at hk
  have hzk : side (p i) (p j) (p k)=0 := (mul_eq_zero.mp hk).resolve_left (ne_of_gt hpos)
  have hmk : k∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzk⟩
  let u := (t k-t a)/(t b-t a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (hmin k hmk)) hpos.le
  have hu1 : u ≤ 1 := (div_le_iff₀ hpos).2 (by linarith [hmax k hmk])
  have ht : u*(t b-t a)=t k-t a := div_mul_cancel₀ _ (ne_of_gt hpos)
  have hrk := parameter_recover _ _ _ hne hzk
  refine ⟨1-u,u,sub_nonneg.mpr hu1,hu,by ring,?_⟩
  rw [hra,hrb,hrk]
  change (1-u) • (p i+t a • (p j-p i))+u • (p i+t b • (p j-p i)) =
    p i+t k • (p j-p i)
  funext e
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  linear_combination ((p j) e-(p i) e)*ht

def maximalSupporting {ι : Type*} (p : ι → P) : Set P :=
  {x | ∀ i j, p i ≠ p j → (∀ k, 0 ≤ side (p i) (p j) (p k)) →
    (∀ k, side (p i) (p j) (p k)=0 → p k ∈ segment ℝ (p i) (p j)) →
    0 ≤ side (p i) (p j) x}

theorem exact_maximal_supporting {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → P)
    (h0 : 0 ∈ interior (convexHull ℝ (range p))) :
    convexHull ℝ (range p) = maximalSupporting p := by
  apply Subset.antisymm
  · intro x hx i j _ h _
    exact side_hull_nonneg p (p i) (p j) h hx
  · intro x hx
    by_contra hn
    obtain ⟨i,j,hne,hbad,hside⟩ := exterior_side p h0 x hn
    obtain ⟨a,b,hab,hside',hmax,c,hc,hscale⟩ := maximal_pair p i j hne hside
    have hh := hx a b hab hside' hmax
    rw [hscale] at hh
    exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg hc hbad)

theorem segment_side_zero (A B z : P) (hz : z ∈ segment ℝ A B) :
    side A B z = 0 := by
  obtain ⟨u,v,_,_,huv,rfl⟩ := hz
  rw [side_combo _ _ _ _ _ _ huv,PolygonFrontierCertificate.side_left,
    PolygonFrontierCertificate.side_right]
  ring

theorem convex_face_gate (A B : P) :
    Convex ℝ {z : P | 0 ≤ side A B z ∧
      (side A B z=0 → z ∈ segment ℝ A B)} := by
  intro x hx y hy u v hu hv huv
  change 0 ≤ side A B x ∧ _ at hx
  change 0 ≤ side A B y ∧ _ at hy
  change 0 ≤ side A B (u • x+v • y) ∧ _
  rw [side_combo _ _ _ _ _ _ huv]
  refine ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1),?_⟩
  intro hz
  by_cases hu0 : u=0
  · have hv1 : v=1 := by linarith
    simp [hu0,hv1] at hz ⊢
    exact hy.2 hz
  by_cases hv0 : v=0
  · have hu1 : u=1 := by linarith
    simp [hu1,hv0] at hz ⊢
    exact hx.2 hz
  have hx0 : side A B x=0 := by
    have hh : u*side A B x=0 := by
      linarith [mul_nonneg hu hx.1,mul_nonneg hv hy.1]
    exact (mul_eq_zero.mp hh).resolve_left hu0
  have hy0 : side A B y=0 := by
    have hh : v*side A B y=0 := by simpa [hx0] using hz
    exact (mul_eq_zero.mp hh).resolve_left hv0
  exact (convex_segment (𝕜 := ℝ) A B) (hx.2 hx0) (hy.2 hy0) hu hv huv

theorem original_face {ι : Type*} (p : ι → P) (i j : ι)
    (hs : ∀ k, 0 ≤ side (p i) (p j) (p k))
    (hm : ∀ k, side (p i) (p j) (p k)=0 → p k ∈ segment ℝ (p i) (p j)) :
    convexHull ℝ (range p) ∩ {x | side (p i) (p j) x=0} =
      segment ℝ (p i) (p j) := by
  have inc : range p ⊆ {z : P | 0 ≤ side (p i) (p j) z ∧
      (side (p i) (p j) z=0 → z∈segment ℝ (p i) (p j))} := by
    rintro _ ⟨k,rfl⟩
    exact ⟨hs k,hm k⟩
  have hg := convexHull_min inc (convex_face_gate (p i) (p j))
  apply Subset.antisymm
  · intro z hz
    exact (hg hz.1).2 hz.2
  · intro z hz
    exact ⟨(convex_convexHull ℝ (range p)).segment_subset
      (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self j)) hz,
      segment_side_zero _ _ _ hz⟩

/-- A finite complete list of distinct maximal faces suffices for
actual area; no reverse membership premise remains. A cyclic order is
not needed to sum the directed determinants. -/
theorem complete_faces_area {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (p : ι → P) (a b : κ → ι)
    (h0 : 0 ∈ interior (convexHull ℝ (range p)))
    (hne : ∀ e, p (a e) ≠ p (b e))
    (hside : ∀ e k, 0 ≤ side (p (a e)) (p (b e)) (p k))
    (hmax : ∀ e k, side (p (a e)) (p (b e)) (p k)=0 →
      p k∈segment ℝ (p (a e)) (p (b e)))
    (hcover : ∀ i j, p i ≠ p j → (∀ k, 0 ≤ side (p i) (p j) (p k)) →
      (∀ k, side (p i) (p j) (p k)=0 → p k∈segment ℝ (p i) (p j)) →
      ∃ e, p (a e)=p i ∧ p (b e)=p j)
    (hdistinct : ∀ e f, e≠f →
      segment ℝ (p (a e)) (p (b e)) ≠ segment ℝ (p (a f)) (p (b f))) :
    MeasureTheory.volume (convexHull ℝ (range p)) =
      ENNReal.ofReal ((∑ e, det (p (a e)) (p (b e)))/2) := by
  apply PolygonFrontierCertificate.original_hull_area p (p ∘ a) (p ∘ b) hside ?_ ?_ h0 hdistinct
  · rw [exact_maximal_supporting p h0]
    intro x hx i j hne' hside' hmax'
    obtain ⟨e,he1,he2⟩ := hcover i j hne' hside' hmax'
    have he := hx e
    change 0 ≤ side (p (a e)) (p (b e)) x at he
    rwa [he1,he2] at he
  · exact fun e => ⟨hne e,original_face p (a e) (b e) (hside e) (hmax e)⟩

#print axioms segment_side_zero
#print axioms convex_face_gate
#print axioms original_face
#print axioms complete_faces_area
#print axioms lin_self_pos
#print axioms parameter_recover
#print axioms parameter_left
#print axioms parameter_right
#print axioms side_scaling
#print axioms maximal_pair
#print axioms exact_maximal_supporting
#print axioms side_reverse
#print axioms side_hull_nonneg
#print axioms exists_off_line
#print axioms first_contact
#print axioms functional_coordinates
#print axioms det_lin_identity
#print axioms determinant_nonzero
#print axioms side_from_functional
#print axioms tilted_coordinate
#print axioms exterior_side
#print axioms exact_all_supporting
end PolygonHullRecovery
