import AffineStretch
import Mathlib.Tactic.FieldSimp

namespace AffineStretch

/-- Choose whole open sides independently, plus arbitrary individual boundary points. -/
def BoundaryPattern (X : Set ℝ) (up down : Prop) : Set Point :=
  {p | (0 < p.2 ∧ up) ∨ (p.2 < 0 ∧ down) ∨ (p.2 = 0 ∧ p.1 ∈ X)}

def boundaryParam (m r : ℝ) (p : Point) : Point :=
  (p.1 - m*(r*p.2), r*p.2)

theorem boundaryParam_fixed (m r x : ℝ) : boundaryParam m r (x,0) = (x,0) := by
  simp [boundaryParam]

theorem boundaryParam_surjective (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Function.Surjective (boundaryParam m r) := by
  intro p
  have hy : r*(p.2/r) = p.2 := by rw [mul_comm r, div_mul_cancel₀ _ hr]
  refine ⟨(p.1 + m*p.2,p.2/r),Prod.ext ?_ hy⟩
  change p.1 + m*p.2 - m*(r*(p.2/r)) = p.1
  rw [hy]
  ring

theorem boundaryParam_mem (m : ℝ) {r : ℝ} (hr : 0 < r)
    (X : Set ℝ) (up down : Prop) (p : Point) :
    boundaryParam m r p ∈ BoundaryPattern X up down ↔ p ∈ BoundaryPattern X up down := by
  have hp : 0 < r*p.2 ↔ 0 < p.2 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hr : r*0 < r*p.2 ↔ 0 < p.2)
  have hn : r*p.2 < 0 ↔ p.2 < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hr : r*p.2 < r*0 ↔ p.2 < 0)
  change ((0 < r*p.2 ∧ up) ∨ (r*p.2 < 0 ∧ down) ∨
      (r*p.2 = 0 ∧ p.1-m*(r*p.2) ∈ X)) ↔
    ((0 < p.2 ∧ up) ∨ (p.2 < 0 ∧ down) ∨ (p.2=0 ∧ p.1∈X))
  rw [hp, hn, mul_eq_zero]
  simp only [hr.ne', false_or]
  by_cases hz : p.2=0 <;> simp [hz]

theorem boundaryParam_image (m : ℝ) {r : ℝ} (hr : 0 < r)
    (X : Set ℝ) (up down : Prop) :
    boundaryParam m r '' BoundaryPattern X up down = BoundaryPattern X up down := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (boundaryParam_mem m hr X up down q).mpr hq
  · intro hp
    obtain ⟨q,rfl⟩ := boundaryParam_surjective m hr.ne' p
    exact ⟨q,(boundaryParam_mem m hr X up down q).mp hp,rfl⟩

/-- One similarity matches every boundary point and transports both open sides onto their images. -/
theorem boundary_match (a b c d e f : ℝ) (hdet : a*d-b*c ≠ 0) :
    ∃ (g : Point → Point) (u : ℝ), 0 < u ∧
      (∀ p q, dist2 (g p) (g q) = u * dist2 p q) ∧
      (∀ x : ℝ, g (x,0) = affine a b c d e f (x,0)) ∧
      ∀ X up down, g '' BoundaryPattern X up down = affine a b c d e f '' BoundaryPattern X up down := by
  let N : ℝ := a^2+c^2
  have hN : 0 < N := by
    by_cases ha : a = 0
    · have hc : c ≠ 0 := by
        intro h
        exact hdet (by simp [ha,h])
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  let l : ℝ := (a*d-b*c)/N
  let m : ℝ := (a*b+c*d)/N
  have hl : l ≠ 0 := div_ne_zero hdet hN.ne'
  let s : ℝ := if 0 < l then 1 else -1
  have hs : s^2 = 1 := by dsimp only [s]; split <;> norm_num
  let r : ℝ := s/l
  have hr : 0 < r := by
    by_cases hp : 0 < l
    · exact div_pos (by simp [s,hp]) hp
    · have hn : l < 0 := lt_of_le_of_ne (le_of_not_gt hp) hl
      exact div_pos_of_neg_of_neg (by simp [s,hp]) hn
  have hrl : r*l=s := div_mul_cancel₀ _ hl
  have hb : b=m*a-l*c := by
    dsimp only [m,l]
    field_simp [hN.ne']
    dsimp only [N]
    ring
  have hd : d=m*c+l*a := by
    dsimp only [m,l]
    field_simp [hN.ne']
    dsimp only [N]
    ring
  let g : Point → Point :=
    fun p => (e + a*p.1 - s*c*p.2, f + c*p.1 + s*a*p.2)
  have hm (p : Point) : g p = affine a b c d e f (boundaryParam m r p) := by
    apply Prod.ext
    · change e+a*p.1-s*c*p.2 = a*(p.1-m*(r*p.2))+b*(r*p.2)+e
      calc
        _ = e+a*p.1-(r*l)*c*p.2 := by rw [hrl]
        _ = _ := by rw [hb]; ring
    · change f+c*p.1+s*a*p.2 = c*(p.1-m*(r*p.2))+d*(r*p.2)+f
      calc
        _ = f+c*p.1+(r*l)*a*p.2 := by rw [hrl]
        _ = _ := by rw [hd]; ring
  refine ⟨g,N,hN,?_,?_,?_⟩
  · intro p q
    calc
      _ = N*((q.1-p.1)^2+s^2*(q.2-p.2)^2) := by
        unfold dist2
        dsimp only [g,N]
        ring
      _ = _ := by rw [hs,one_mul,dist2]
  · intro x
    rw [hm (x,0),boundaryParam_fixed]
  · intro X up down
    have hg : g = affine a b c d e f ∘ boundaryParam m r := funext hm
    calc
      _ = affine a b c d e f '' (boundaryParam m r '' BoundaryPattern X up down) := by
        rw [hg]
        exact (Set.image_image (affine a b c d e f) (boundaryParam m r) _).symm
      _ = _ := by rw [boundaryParam_image m hr X up down]

theorem boundary_pattern_all_affine_images (X : Set ℝ) (up down : Prop) :
    AllAffineImages (BoundaryPattern X up down) := by
  intro a b c d e f hdet
  obtain ⟨g,u,hu,hd,_,hm⟩ := boundary_match a b c d e f hdet
  exact ⟨g,u,hu,hm X up down,fun p _ q _ => hd p q⟩

#print axioms boundaryParam_image
#print axioms boundary_match
#print axioms boundary_pattern_all_affine_images

end AffineStretch
