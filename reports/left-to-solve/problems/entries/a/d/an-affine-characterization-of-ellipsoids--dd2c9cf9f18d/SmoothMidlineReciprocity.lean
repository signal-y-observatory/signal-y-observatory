import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set
namespace SmoothMidlineReciprocity

abbrev P := ℝ × ℝ

/-- Opposite supporting points with actual unique extrema.
The positive separation keeps the normal nontrivial. -/
def Opposite (C : Set P) (L : P →ₗ[ℝ] ℝ) (p q : P) : Prop :=
  p∈C ∧ q∈C ∧ L q<L p ∧
    ∀ z∈C, (L q≤L z ∧ L z≤L p) ∧
      (L z=L p→z=p) ∧ (L z=L q→z=q)

theorem opposite_swap (C : Set P) (L : P →ₗ[ℝ] ℝ) (p q : P)
    (h : Opposite C L p q) : Opposite C (-L) q p := by
  obtain ⟨hp,hq,he,hb⟩ := h
  refine ⟨hq,hp,by simp; linarith,?_⟩
  intro z hz
  obtain ⟨⟨hl,hu⟩,hup,hlo⟩ := hb z hz
  simp only [LinearMap.neg_apply,neg_le_neg_iff,neg_inj]
  exact ⟨⟨hu,hl⟩,hlo,hup⟩

theorem opposite_distinct (C : Set P) (L : P →ₗ[ℝ] ℝ) (p q : P)
    (h : Opposite C L p q) : p≠q := by
  intro he
  have hp := h.2.2.1
  rw [he] at hp
  exact (lt_irrefl _ hp)

theorem linear_read (L : P →ₗ[ℝ] ℝ) (z : P) :
    L z=z.1*L (1,0)+z.2*L (0,1) := by
  have he : z=z.1 • ((1,0):P)+z.2 • ((0,1):P) := by apply Prod.ext <;> simp
  calc
    _ = L (z.1 • ((1,0):P)+z.2 • ((0,1):P)) := congrArg L he
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

def det (a b : P) : ℝ := a.1*b.2-a.2*b.1

theorem det_kernel (L : P →ₗ[ℝ] ℝ) (hne : ∃ z,L z≠0)
    (u w : P) (hu : L u=0) (hw : L w=0) : det u w=0 := by
  rw [linear_read] at hu hw
  by_cases h : L (1,0)=0
  · have h' : L (0,1)≠0 := by
      intro h'
      obtain ⟨z,hz⟩ := hne
      apply hz
      rw [linear_read,h,h']; ring
    rw [h,mul_zero,zero_add,mul_eq_zero] at hu hw
    unfold det
    rw [hu.resolve_right h',hw.resolve_right h']; ring
  · have he : det u w * L (1,0)=0 := by
      unfold det
      nlinarith only [congrArg (fun r : ℝ => w.2*r) hu,congrArg (fun r : ℝ=>u.2*r) hw]
    exact (mul_eq_zero.mp he).resolve_right h

theorem parallel_recover (u w : P) (hu : u≠0) (h : det u w=0) :
    ∃ r : ℝ, w=r • u := by
  by_cases h₁ : u.1=0
  · have h₂ : u.2≠0 := by intro he; exact hu (Prod.ext h₁ he)
    have hw₁ : w.1=0 := by
      unfold det at h; rw [h₁,zero_mul,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h₂
    refine ⟨w.2/u.2,?_⟩
    apply Prod.ext
    · change w.1=(w.2/u.2)*u.1; rw [hw₁,h₁,mul_zero]
    · change w.2=(w.2/u.2)*u.2; field_simp
  · refine ⟨w.1/u.1,?_⟩
    apply Prod.ext
    · change w.1=(w.1/u.1)*u.1; field_simp
    · change w.2=(w.1/u.1)*u.2
      unfold det at h
      field_simp [h₁]; linarith

/-- Opposite-support chords are longest in their own displacement
direction. If another opposite-support chord has that direction and
orientation, both witnesses must coincide, not merely their lengths. -/
theorem oriented_diameter_unique (C : Set P) (L M : P →ₗ[ℝ] ℝ)
    (p q r s : P) (h : Opposite C L p q) (h' : Opposite C M r s)
    (c : ℝ) (hc : 0<c) (he : r-s=c • (p-q)) : r=p ∧ s=q := by
  obtain ⟨hp,hq,hsep,hb⟩ := h
  obtain ⟨hr,hs,hsep',hb'⟩ := h'
  have hL := congrArg L he
  have hM := congrArg M he
  rw [map_sub,map_smul,map_sub] at hL hM
  simp only [smul_eq_mul] at hL hM
  have hLwidth : L r-L s≤L p-L q := by linarith [(hb r hr).1.2,(hb s hs).1.1]
  have hMwidth : M p-M q≤M r-M s := by linarith [(hb' p hp).1.2,(hb' q hq).1.1]
  have hc₁ : c≤1 := by
    apply le_of_mul_le_mul_right ?_ (sub_pos.mpr hsep)
    linarith [hL,hLwidth]
  have hMp : 0<M p-M q := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hc.le hn
    linarith
  have hc₂ : 1≤c := by
    apply le_of_mul_le_mul_right ?_ hMp
    linarith [hM,hMwidth]
  have heq : c=1 := le_antisymm hc₁ hc₂
  rw [heq,one_mul] at hL
  have hrL : L r=L p := by linarith [(hb r hr).1.2,(hb s hs).1.1,hL]
  have hsL : L s=L q := by linarith [(hb r hr).1.2,(hb s hs).1.1,hL]
  exact ⟨(hb r hr).2.1 hrL,(hb s hs).2.2 hsL⟩

theorem diameter_unique (C : Set P) (L M : P →ₗ[ℝ] ℝ)
    (p q r s : P) (h : Opposite C L p q) (h' : Opposite C M r s)
    (c : ℝ) (hc : c≠0) (he : r-s=c • (p-q)) :
    (r=p ∧ s=q) ∨ (r=q ∧ s=p) := by
  rcases lt_or_gt_of_ne hc with hneg|hpos
  · have hsw : s-r= (-c) • (p-q) := by rw [neg_smul,← he]; abel
    have h := oriented_diameter_unique C L (-M) p q s r h (opposite_swap C M r s h') (-c) (neg_pos.mpr hneg) hsw
    exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl (oriented_diameter_unique C L M p q r s h h' c hpos he)

/-- Two nontrivial opposite-support chords in the kernel of the same
normal necessarily recover the same unordered pair of sites. -/
theorem kernel_diameter_unique (C : Set P) (N L M : P →ₗ[ℝ] ℝ)
    (hN : ∃ z,N z≠0) (p q r s : P)
    (h : Opposite C L p q) (h' : Opposite C M r s)
    (hpq : N p=N q) (hrs : N r=N s) :
    (r=p ∧ s=q) ∨ (r=q ∧ s=p) := by
  have hp : p-q≠0 := fun hzero=>opposite_distinct C L p q h (sub_eq_zero.mp hzero)
  have hq : r-s≠0 := fun hzero=>opposite_distinct C M r s h' (sub_eq_zero.mp hzero)
  have hpu : N (p-q)=0 := by rw [map_sub,hpq,sub_self]
  have hqu : N (r-s)=0 := by rw [map_sub,hrs,sub_self]
  obtain ⟨c,hc⟩ := parallel_recover _ _ hp (det_kernel N hN _ _ hpu hqu)
  have hc' : c≠0 := by intro he; rw [he,zero_smul] at hc; exact hq hc
  exact diameter_unique C L M p q r s h h' c hc' hc

/-- Smoothness is used only as uniqueness of the oriented support
normal at an original supporting point. This property is kept
explicit rather than silently inferred from strict convexity. -/
def UniqueNormal (C : Set P) : Prop :=
  ∀ (p q r : P) (L M : P →ₗ[ℝ] ℝ),
    Opposite C L p q → Opposite C M p r →
      ∃ c : ℝ, c≠0 ∧ ∀ z,L z=c*M z

/-- The proposed first-variation gate. For every support pair x,x',
an actual opposite-support pair p,q has its halfway normal reading
through x, and its chord is parallel to the tangent at x.
This is a hypothesis, NOT yet derived from area constancy. -/
def TangentialGate (C : Set P) : Prop :=
  ∀ (x x' : P) (L : P →ₗ[ℝ] ℝ), Opposite C L x x' →
    ∃ p q : P, ∃ M : P →ₗ[ℝ] ℝ, Opposite C M p q ∧
      M p+M q=2*M x ∧ L p=L q

/-- The area-variation gate, if established, recovers reciprocity:
the original support pair x,x' and its paired chord p,q have the
same midpoint readings in both directions. In particular p,q is
an affine diameter on the halfway line of the x,x' support strip. -/
theorem reciprocal_midline (C : Set P) (hreg : UniqueNormal C) (hgate : TangentialGate C)
    (x x' : P) (L : P →ₗ[ℝ] ℝ) (hx : Opposite C L x x') :
    ∃ p q : P, ∃ M : P →ₗ[ℝ] ℝ, Opposite C M p q ∧
      L p=L q ∧ L p+L q=L x+L x' ∧
      M x=M x' ∧ M x+M x'=M p+M q := by
  obtain ⟨p,q,M,hpq,hBal,hTan⟩ := hgate x x' L hx
  obtain ⟨r,s,N,hrs,hBal',hTan'⟩ := hgate x' x (-L) (opposite_swap C L x x' hx)
  have hLn : ∃ z,L z≠0 := by
    by_contra! h
    have he := hx.2.2.1
    rw [h x,h x'] at he; exact (lt_irrefl 0 he)
  have hMn : ∃ z,M z≠0 := by
    by_contra! h
    have he := hpq.2.2.1
    rw [h p,h q] at he; exact (lt_irrefl 0 he)
  have hTan'' : L r=L s := by simpa using hTan'
  have hMxx : M x=M x' := by
    rcases kernel_diameter_unique C L M N hLn p q r s hpq hrs hTan hTan'' with ⟨hr,hs⟩|⟨hr,hs⟩
    · rw [hr,hs] at hrs hBal'
      obtain ⟨c,hc,hprop⟩ := hreg p q q N M hrs hpq
      have h := hprop
      rw [h p,h q,h x'] at hBal'
      have hh : c*(M x-M x')=0 := by nlinarith [congrArg (fun z : ℝ=>c*z) hBal,hBal']
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)
    · rw [hr,hs] at hrs hBal'
      obtain ⟨c,hc,hprop⟩ := hreg p q q (-N) M (opposite_swap C N q p hrs) hpq
      have h (z : P) : N z= -c*M z := by
        have he := hprop z
        rw [LinearMap.neg_apply] at he; linarith
      rw [h q,h p,h x'] at hBal'
      have hh : c*(M x-M x')=0 := by nlinarith [congrArg (fun z : ℝ=>c*z) hBal,hBal']
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)
  obtain ⟨u,w,F,huw,hBal'',hTan''' ⟩ := hgate p q M hpq
  have hLsum : L p+L q=L x+L x' := by
    rcases kernel_diameter_unique C M L F hMn x x' u w hx huw hMxx hTan''' with ⟨hu,hw⟩|⟨hu,hw⟩
    · rw [hu,hw] at huw hBal''
      obtain ⟨c,hc,hprop⟩ := hreg x x' x' F L huw hx
      have h := hprop
      rw [h x,h x',h p] at hBal''
      have hh : c*(L x+L x'-2*L p)=0 := by nlinarith
      have he := (mul_eq_zero.mp hh).resolve_left hc
      linarith [hTan]
    · rw [hu,hw] at huw hBal''
      obtain ⟨c,hc,hprop⟩ := hreg x x' x' (-F) L (opposite_swap C F x' x huw) hx
      have h (z : P) : F z= -c*L z := by
        have he := hprop z
        rw [LinearMap.neg_apply] at he; linarith
      rw [h x',h x,h p] at hBal''
      have hh : c*(L x+L x'-2*L p)=0 := by nlinarith
      have he := (mul_eq_zero.mp hh).resolve_left hc
      linarith [hTan]
  exact ⟨p,q,M,hpq,hTan,hLsum,hMxx,by linarith⟩

/-- No differentiability of the direction pairing is needed for
the pointwise common midpoint once reciprocal balanced readings
are recovered. -/
theorem reciprocal_midpoint (C : Set P) (hreg : UniqueNormal C) (hgate : TangentialGate C)
    (x x' : P) (L : P →ₗ[ℝ] ℝ) (hx : Opposite C L x x') :
    ∃ p q : P, ∃ M : P →ₗ[ℝ] ℝ, Opposite C M p q ∧
      L p=L q ∧ x+x'=p+q := by
  obtain ⟨p,q,M,hpq,hTan,hLsum,hMxx,hMsum⟩ := reciprocal_midline C hreg hgate x x' L hx
  let w := x+x'-(p+q)
  have hLw : L w=0 := by unfold w; rw [map_sub,map_add,map_add,← hLsum,sub_self]
  have hMw : M w=0 := by unfold w; rw [map_sub,map_add,map_add,hMsum,sub_self]
  have hLn : ∃ z,L z≠0 := by
    by_contra! h; have he := hx.2.2.1; rw [h x,h x'] at he; exact (lt_irrefl 0 he)
  have hpqne : p-q≠0 := fun h=>opposite_distinct C M p q hpq (sub_eq_zero.mp h)
  have hLchord : L (p-q)=0 := by rw [map_sub,hTan,sub_self]
  obtain ⟨c,hc⟩ := parallel_recover _ _ hpqne (det_kernel L hLn _ _ hLchord hLw)
  rw [hc,map_smul,map_sub,smul_eq_mul] at hMw
  have hz : c=0 := (mul_eq_zero.mp hMw).resolve_right (ne_of_gt (sub_pos.mpr hpq.2.2.1))
  rw [hz,zero_smul] at hc
  exact ⟨p,q,M,hpq,hTan,sub_eq_zero.mp hc⟩

#print axioms opposite_swap
#print axioms opposite_distinct
#print axioms linear_read
#print axioms det_kernel
#print axioms parallel_recover
#print axioms oriented_diameter_unique
#print axioms diameter_unique
#print axioms kernel_diameter_unique
#print axioms reciprocal_midline
#print axioms reciprocal_midpoint
end SmoothMidlineReciprocity
