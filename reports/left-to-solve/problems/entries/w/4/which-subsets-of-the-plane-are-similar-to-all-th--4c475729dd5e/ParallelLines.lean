import AffineStretch
import Mathlib.Tactic.FieldSimp

namespace AffineStretch

def ParallelLines (offsets : Set ℝ) : Set Point := {p | p.2 ∈ offsets}

def slide (l m : ℝ) (p : Point) : Point := (l*p.1-m*p.2, p.2)

def normalReading (a c e f : ℝ) (p : Point) : ℝ :=
  -c * (p.1 - e) + a * (p.2 - f)

theorem affine_normalReading (a b c d e f : ℝ) (p : Point) :
    normalReading a c e f (affine a b c d e f p) = (a*d-b*c)*p.2 := by
  unfold normalReading affine
  dsimp
  ring

theorem slide_lines (offsets : Set ℝ) {l : ℝ} (hl : l ≠ 0) (m : ℝ) :
    slide l m '' ParallelLines offsets = ParallelLines offsets := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  · intro hp
    refine ⟨((p.1+m*p.2)/l,p.2), hp, Prod.ext ?_ rfl⟩
    change l*((p.1+m*p.2)/l)-m*p.2 = p.1
    rw [mul_comm l, div_mul_cancel₀ _ hl]
    ring

/-- One plane similarity, chosen before choosing any set of offsets. -/
theorem parallel_match (a b c d e f : ℝ) (hdet : a*d-b*c ≠ 0) :
    ∃ (g : Point → Point) (scale : ℝ), 0 < scale ∧
      (∀ p q, dist2 (g p) (g q) = scale * dist2 p q) ∧
      (∀ p, normalReading a c e f (g p) = (a*d-b*c)*p.2) ∧
      ∀ offsets, g '' ParallelLines offsets = affine a b c d e f '' ParallelLines offsets := by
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
  have hb : b = m*a-l*c := by
    dsimp only [m,l]
    field_simp [hN.ne']
    dsimp only [N]
    ring
  have hd : d = m*c+l*a := by
    dsimp only [m,l]
    field_simp [hN.ne']
    dsimp only [N]
    ring
  let g : Point → Point := fun p => (e+l*(a*p.1-c*p.2), f+l*(c*p.1+a*p.2))
  have hm (p : Point) : g p = affine a b c d e f (slide l m p) := by
    apply Prod.ext
    · change e+l*(a*p.1-c*p.2) = a*(l*p.1-m*p.2)+b*p.2+e
      rw [hb]
      ring
    · change f+l*(c*p.1+a*p.2) = c*(l*p.1-m*p.2)+d*p.2+f
      rw [hd]
      ring
  refine ⟨g,l^2*N,mul_pos (sq_pos_of_ne_zero hl) hN,?_,?_,?_⟩
  · intro p q
    unfold dist2
    dsimp only [g,N]
    ring
  · intro p
    rw [hm p]
    exact affine_normalReading a b c d e f (slide l m p)
  · intro offsets
    have hg : g = affine a b c d e f ∘ slide l m := funext hm
    calc
      _ = affine a b c d e f '' (slide l m '' ParallelLines offsets) := by
        rw [hg]
        exact (Set.image_image (affine a b c d e f) (slide l m) (ParallelLines offsets)).symm
      _ = _ := by rw [slide_lines offsets hl m]

theorem parallel_lines_all_affine_images (offsets : Set ℝ) :
    AllAffineImages (ParallelLines offsets) := by
  intro a b c d e f hdet
  obtain ⟨g,u,hu,hd,_,hm⟩ := parallel_match a b c d e f hdet
  exact ⟨g,u,hu,hm offsets,fun p _ q _ => hd p q⟩

#print axioms affine_normalReading
#print axioms parallel_match
#print axioms parallel_lines_all_affine_images

end AffineStretch
