import AffineStretch
import Mathlib.Tactic.FieldSimp

namespace AffineStretch

def along (o v : Point) (t : ℝ) : Point := (o.1 + t * v.1, o.2 + t * v.2)

def InLine (S : Set Point) : Prop :=
  ∃ o v : Point, v ≠ (0, 0) ∧ ∀ p ∈ S, ∃ t : ℝ, p = along o v t

theorem noTriangle_inLine {S : Set Point} (hn : ¬ HasTriangle S) : InLine S := by
  classical
  have hunit : ((1,0) : Point) ≠ (0,0) := by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)
  by_cases htwo : ∃ a ∈ S, ∃ b ∈ S, b ≠ a
  · obtain ⟨a, ha, b, hb, hba⟩ := htwo
    have hv : (b.1 - a.1, b.2 - a.2) ≠ ((0, 0) : Point) := by
      intro h
      apply hba
      exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
        (sub_eq_zero.mp (congrArg Prod.snd h))
    refine ⟨a, (b.1-a.1, b.2-a.2), hv, ?_⟩
    intro p hp
    have hd : det a b p = 0 := by
      by_contra h
      exact hn ⟨a, ha, b, hb, p, hp, h⟩
    have hcross := sub_eq_zero.mp (show
      (b.1-a.1)*(p.2-a.2) - (b.2-a.2)*(p.1-a.1) = 0 from hd)
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2-a.2 ≠ 0 := fun h => hv (by simp [hx,h])
      refine ⟨(p.2-a.2)/(b.2-a.2), Prod.ext ?_ ?_⟩
      · have hx' : p.1-a.1 = 0 := by
          rw [hx, zero_mul] at hcross
          exact (mul_eq_zero.mp hcross.symm).resolve_left hy
        change p.1 = a.1 + ((p.2-a.2)/(b.2-a.2))*(b.1-a.1)
        simp [hx, sub_eq_zero.mp hx']
      · change p.2 = a.2 + ((p.2-a.2)/(b.2-a.2))*(b.2-a.2)
        rw [div_mul_cancel₀ _ hy]
        ring
    · refine ⟨(p.1-a.1)/(b.1-a.1), Prod.ext ?_ ?_⟩
      · change p.1 = a.1 + ((p.1-a.1)/(b.1-a.1))*(b.1-a.1)
        rw [div_mul_cancel₀ _ hx]
        ring
      · change p.2 = a.2 + ((p.1-a.1)/(b.1-a.1))*(b.2-a.2)
        field_simp [hx]
        nlinarith only [hcross]
  · by_cases hs : S.Nonempty
    · obtain ⟨a, ha⟩ := hs
      refine ⟨a, (1, 0), hunit, ?_⟩
      intro p hp
      have he : p = a := by
        by_contra h
        exact htwo ⟨a, ha, p, hp, h⟩
      exact ⟨0, by simp [along, he]⟩
    · exact ⟨(0,0), (1,0), hunit, fun p hp => (hs ⟨p,hp⟩).elim⟩

def planeSim (o o' : Point) (α β : ℝ) (p : Point) : Point :=
  (o'.1 + α*(p.1-o.1) - β*(p.2-o.2),
   o'.2 + β*(p.1-o.1) + α*(p.2-o.2))

theorem planeSim_dist (o o' : Point) (α β : ℝ) (p q : Point) :
    dist2 (planeSim o o' α β p) (planeSim o o' α β q) =
      (α^2 + β^2) * dist2 p q := by
  unfold dist2 planeSim
  dsimp
  ring

/-- A single plane similarity matches the affine map on the whole line. -/
theorem match_line (o v : Point) (hv : v ≠ (0,0)) (a b c d e f : ℝ)
    (hdet : a*d-b*c ≠ 0) :
    ∃ (g : Point → Point) (u : ℝ), 0 < u ∧
      (∀ p q, dist2 (g p) (g q) = u * dist2 p q) ∧
      ∀ t : ℝ, g (along o v t) = affine a b c d e f (along o v t) := by
  let w : Point := (a*v.1+b*v.2,c*v.1+d*v.2)
  have hw : w ≠ (0,0) := by
    intro he
    have hx : a*v.1+b*v.2=0 := congrArg Prod.fst he
    have hy : c*v.1+d*v.2=0 := congrArg Prod.snd he
    have hz₁ : (a*d-b*c)*v.1=0 := by nlinarith only [congrArg (d * ·) hx, congrArg (b * ·) hy]
    have hz₂ : (a*d-b*c)*v.2=0 := by nlinarith only [congrArg (a * ·) hy, congrArg (c * ·) hx]
    exact hv (Prod.ext ((mul_eq_zero.mp hz₁).resolve_left hdet)
      ((mul_eq_zero.mp hz₂).resolve_left hdet))
  let N : ℝ := v.1^2+v.2^2
  have hN : 0 < N := by
    by_cases h : v.1 = 0
    · have hh : v.2 ≠ 0 := fun hy => hv (Prod.ext h hy)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hh)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  let α : ℝ := (v.1*w.1+v.2*w.2)/N
  let β : ℝ := (v.1*w.2-v.2*w.1)/N
  have h₁ : α*v.1-β*v.2=w.1 := by
    dsimp only [α,β]
    field_simp [hN.ne']
    dsimp only [N]
    ring
  have h₂ : β*v.1+α*v.2=w.2 := by
    dsimp only [α,β]
    field_simp [hN.ne']
    dsimp only [N]
    ring
  have hpos : 0 < α^2+β^2 := by
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := by
        intro h
        have hx : 0 = w.1 := by simpa [hα,h] using h₁
        have hy : 0 = w.2 := by simpa [hα,h] using h₂
        exact hw (Prod.ext hx.symm hy.symm)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hβ)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hα) (sq_nonneg _)
  let o' := affine a b c d e f o
  refine ⟨planeSim o o' α β, α^2+β^2, hpos, planeSim_dist o o' α β, ?_⟩
  intro t
  apply Prod.ext
  · change o'.1 + α * (o.1+t*v.1-o.1) - β * (o.2+t*v.2-o.2) =
      a*(o.1+t*v.1)+b*(o.2+t*v.2)+e
    calc
      _ = o'.1 + t*(α*v.1-β*v.2) := by ring
      _ = _ := by rw [h₁]; dsimp [o', w, affine]; ring
  · change o'.2 + β * (o.1+t*v.1-o.1) + α * (o.2+t*v.2-o.2) =
      c*(o.1+t*v.1)+d*(o.2+t*v.2)+f
    calc
      _ = o'.2 + t*(β*v.1+α*v.2) := by ring
      _ = _ := by rw [h₂]; dsimp [o', w, affine]; ring

theorem inLine_allAffineImages {S : Set Point} (h : InLine S) : AllAffineImages S := by
  obtain ⟨o, v, hv, hs⟩ := h
  intro a b c d e f hdet
  obtain ⟨g, u, hu, hd, hm⟩ := match_line o v hv a b c d e f hdet
  have hagree (p : Point) (hp : p ∈ S) : g p = affine a b c d e f p := by
    obtain ⟨t, rfl⟩ := hs p hp
    exact hm t
  refine ⟨g, u, hu, ?_, fun p _ q _ => hd p q⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p,hp,(hagree p hp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p,hp,hagree p hp⟩

theorem bounded_classification {S : Set Point} (hB : DistanceBounded S) :
    AllAffineImages S ↔ InLine S := by
  refine ⟨?_, inLine_allAffineImages⟩
  intro h
  exact noTriangle_inLine (fun ht => not_all_affine_images hB ht h)

#print axioms match_line
#print axioms bounded_classification

end AffineStretch
