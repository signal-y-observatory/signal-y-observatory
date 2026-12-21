import AffineStretch
import Mathlib.Tactic.FieldSimp

namespace AffineStretch

def curve (t : ℝ) : Point := (t, t^2)

def Parabola : Set Point := Set.range curve

/-- Extend the curve reparameterization to the whole plane. -/
def parabolaParam (k h : ℝ) (p : Point) : Point :=
  (k + h*p.1, k^2 + 2*k*h*p.1 + h^2*p.2)

theorem parabolaParam_curve (k h s : ℝ) :
    parabolaParam k h (curve s) = curve (k+h*s) := by
  apply Prod.ext
  · rfl
  · change k^2+2*k*h*s+h^2*s^2 = (k+h*s)^2
    ring

/-- Match the full plane after the affine change that preserves the parabola. -/
theorem parabola_plane_match (a b c d e f : ℝ) (hdet : a*d-b*c ≠ 0) :
    ∃ (g : Point → Point) (u k h : ℝ), 0 < u ∧ h ≠ 0 ∧
      (∀ p q, dist2 (g p) (g q) = u * dist2 p q) ∧
      ∀ p : Point, g p = affine a b c d e f (parabolaParam k h p) := by
  let N : ℝ := b^2 + d^2
  have hN : 0 < N := by
    by_cases hb : b = 0
    · have hd : d ≠ 0 := by
        intro h
        exact hdet (by simp [hb, h])
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hb) (sq_nonneg _)
  let k : ℝ := -(a*b+c*d)/(2*N)
  let h : ℝ := (a*d-b*c)/N
  have hh : h ≠ 0 := div_ne_zero hdet hN.ne'
  have hx : a + 2*k*b = h*d := by
    dsimp only [k,h]
    field_simp [hN.ne']
    dsimp only [N]
    ring
  have hy : c + 2*k*d = -h*b := by
    dsimp only [k,h]
    field_simp [hN.ne']
    dsimp only [N]
    ring
  let z := affine a b c d e f (curve k)
  let g : Point → Point :=
    fun p => (z.1 + h^2*(d*p.1 + b*p.2), z.2 + h^2*(-b*p.1 + d*p.2))
  refine ⟨g, (h^2)^2*N, k, h, mul_pos (sq_pos_of_ne_zero (pow_ne_zero 2 hh)) hN,
    hh, ?_, ?_⟩
  · intro p q
    unfold dist2
    dsimp only [g, N]
    ring
  · intro p
    apply Prod.ext
    · change a*k + b*k^2 + e + h^2*(d*p.1 + b*p.2) =
        a*(k+h*p.1) + b*(k^2+2*k*h*p.1+h^2*p.2) + e
      have hx' : a = h*d - 2*k*b := by linarith only [hx]
      rw [hx']
      ring
    · change c*k + d*k^2 + f + h^2*(-b*p.1 + d*p.2) =
        c*(k+h*p.1) + d*(k^2+2*k*h*p.1+h^2*p.2) + f
      have hy' : c = -h*b - 2*k*d := by linarith only [hy]
      rw [hy']
      ring

/-- Restrict the plane match to the original curve. -/
theorem parabola_match (a b c d e f : ℝ) (hdet : a*d-b*c ≠ 0) :
    ∃ (g : Point → Point) (u k h : ℝ), 0 < u ∧ h ≠ 0 ∧
      (∀ p q, dist2 (g p) (g q) = u * dist2 p q) ∧
      ∀ s : ℝ, g (curve s) = affine a b c d e f (curve (k + h*s)) := by
  obtain ⟨g,u,k,h,hu,hh,hd,hm⟩ := parabola_plane_match a b c d e f hdet
  refine ⟨g,u,k,h,hu,hh,hd,fun s => ?_⟩
  rw [hm (curve s), parabolaParam_curve]

theorem parabola_all_affine_images : AllAffineImages Parabola := by
  intro a b c d e f hdet
  obtain ⟨g,u,k,h,hu,hh,hd,hm⟩ := parabola_match a b c d e f hdet
  refine ⟨g,u,hu,?_,fun p _ q _ => hd p q⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨s, rfl⟩ := hp
    exact ⟨curve (k+h*s), ⟨k+h*s,rfl⟩, (hm s).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t,rfl⟩ := hp
    let s := (t-k)/h
    have hparam : k+h*s=t := by
      dsimp only [s]
      rw [mul_comm h, div_mul_cancel₀ _ hh]
      ring
    have hmatch := hm s
    rw [hparam] at hmatch
    exact ⟨curve s, ⟨s,rfl⟩, hmatch⟩

#print axioms parabola_plane_match
#print axioms parabola_match
#print axioms parabola_all_affine_images

end AffineStretch
