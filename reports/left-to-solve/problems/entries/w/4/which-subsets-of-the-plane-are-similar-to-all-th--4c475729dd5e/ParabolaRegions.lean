import AffineParabola

namespace AffineStretch

def residual (p : Point) : ℝ := p.2 - p.1^2

def region (R : Set ℝ) : Set Point := {p | residual p ∈ R}

def AboveParabola : Set Point := region {t | 0 < t}
def BelowParabola : Set Point := region {t | t < 0}

theorem residual_param (k h : ℝ) (p : Point) :
    residual (parabolaParam k h p) = h^2 * residual p := by
  unfold residual parabolaParam
  dsimp
  ring

theorem param_surjective (k : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Function.Surjective (parabolaParam k h) := by
  intro p
  let x := (p.1-k)/h
  let y := (p.2-k^2-2*k*h*x)/(h^2)
  refine ⟨(x,y), Prod.ext ?_ ?_⟩
  · change k+h*x = p.1
    dsimp only [x]
    rw [mul_comm h, div_mul_cancel₀ _ hh]
    ring
  · change k^2+2*k*h*x+h^2*y = p.2
    dsimp only [y]
    rw [mul_comm (h^2), div_mul_cancel₀ _ (pow_ne_zero 2 hh)]
    ring

theorem region_param (k : ℝ) {h : ℝ} (hh : h ≠ 0)
    (R : Set ℝ) (hR : ∀ t : ℝ, h^2*t ∈ R ↔ t ∈ R) :
    parabolaParam k h '' region R = region R := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change residual q ∈ R at hq
    change residual (parabolaParam k h q) ∈ R
    rw [residual_param]
    exact (hR (residual q)).mpr hq
  · intro hp
    obtain ⟨q,rfl⟩ := param_surjective k hh p
    change residual (parabolaParam k h q) ∈ R at hp
    rw [residual_param] at hp
    exact ⟨q,(hR (residual q)).mp hp,rfl⟩

theorem mem_parabola_iff (p : Point) : p ∈ Parabola ↔ residual p = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    simp [curve,residual]
  · intro hp
    exact ⟨p.1,Prod.ext rfl (sub_eq_zero.mp hp).symm⟩

theorem parabola_complement_region : Parabolaᶜ = region {t | t ≠ 0} := by
  ext p
  change (¬ p ∈ Parabola) ↔ residual p ≠ 0
  rw [mem_parabola_iff]

/-- The same similarity works on both open sides and the entire complement. -/
theorem parabola_regions_match (a b c d e f : ℝ) (hdet : a*d-b*c ≠ 0) :
    ∃ (g : Point → Point) (u : ℝ), 0 < u ∧
      (∀ p q, dist2 (g p) (g q) = u * dist2 p q) ∧
      g '' AboveParabola = affine a b c d e f '' AboveParabola ∧
      g '' BelowParabola = affine a b c d e f '' BelowParabola ∧
      g '' Parabolaᶜ = affine a b c d e f '' Parabolaᶜ := by
  obtain ⟨g,u,k,h,hu,hh,hd,hm⟩ := parabola_plane_match a b c d e f hdet
  have hh2 : 0 < h^2 := sq_pos_of_ne_zero hh
  have htransport (R : Set ℝ) (hR : ∀ t : ℝ, h^2*t ∈ R ↔ t ∈ R) :
      g '' region R = affine a b c d e f '' region R := by
    have hfun : g = affine a b c d e f ∘ parabolaParam k h := funext hm
    calc
      _ = affine a b c d e f '' (parabolaParam k h '' region R) := by
        rw [hfun]
        exact (Set.image_image (affine a b c d e f) (parabolaParam k h) (region R)).symm
      _ = _ := by rw [region_param k hh R hR]
  refine ⟨g,u,hu,hd,?_,?_,?_⟩
  · apply htransport
    intro t
    change 0 < h^2*t ↔ 0 < t
    constructor
    · intro ht
      by_cases hp : 0 < t
      · exact hp
      · exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hh2.le (le_of_not_gt hp)) ht).elim
    · exact fun ht => mul_pos hh2 ht
  · apply htransport
    intro t
    change h^2*t < 0 ↔ t < 0
    constructor
    · intro ht
      by_cases hp : t < 0
      · exact hp
      · exact (not_lt_of_ge (mul_nonneg hh2.le (le_of_not_gt hp)) ht).elim
    · exact fun ht => mul_neg_of_pos_of_neg hh2 ht
  · rw [parabola_complement_region]
    apply htransport
    intro t
    change h^2*t ≠ 0 ↔ t ≠ 0
    exact ⟨fun hprod he => hprod (by rw [he,mul_zero]), fun ht => mul_ne_zero hh2.ne' ht⟩

theorem parabola_regions_all_affine_images :
    AllAffineImages AboveParabola ∧ AllAffineImages BelowParabola ∧ AllAffineImages Parabolaᶜ := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d e f hdet
    obtain ⟨g,u,hu,hd,ha,_,_⟩ := parabola_regions_match a b c d e f hdet
    exact ⟨g,u,hu,ha,fun p _ q _ => hd p q⟩
  · intro a b c d e f hdet
    obtain ⟨g,u,hu,hd,_,hb,_⟩ := parabola_regions_match a b c d e f hdet
    exact ⟨g,u,hu,hb,fun p _ q _ => hd p q⟩
  · intro a b c d e f hdet
    obtain ⟨g,u,hu,hd,_,_,hc⟩ := parabola_regions_match a b c d e f hdet
    exact ⟨g,u,hu,hc,fun p _ q _ => hd p q⟩

#print axioms residual_param
#print axioms parabola_regions_match
#print axioms parabola_regions_all_affine_images

end AffineStretch
