import RobustSpectrumEnergy
import MomentInterpolation

/-! Proposition 6.1 preparation: count all quadruples with a specified
original first address; remove only the over-popular addresses.
The surviving set is a subset, never a substitute quotient, so the
robust fourth moment and eighth moment remain on the same carrier. -/

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open Finset SpectrumFourierMoment MomentInterpolation

namespace SpectrumPopularityTrim

section General
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def degree (P : Finset G) (x : G) : ℕ :=
  ((collisions P 2).filter fun a => (a.1 0:G)=x).card

def kept (P : Finset G) (T : ℝ) : Finset G :=
  P.filter fun x => (degree P x:ℝ)≤T

def removed (P : Finset G) (T : ℝ) : Finset G :=
  P.filter fun x => T<(degree P x:ℝ)

theorem degree_sum (P : Finset G) : ∑ x ∈ P, degree P x = (collisions P 2).card := by
  unfold degree
  exact (card_eq_sum_card_fiberwise (s := collisions P 2) (t := P) (f := fun (a : (Fin 2 → ↥P) × (Fin 2 → ↥P)) => (a.1 0:G))
    (fun a _ => (a.1 0).property)).symm

theorem kept_subset (P : Finset G) (T : ℝ) : kept P T⊆P := filter_subset _ _

theorem split_card (P : Finset G) (T : ℝ) :
    (kept P T).card+(removed P T).card=P.card := by
  unfold kept removed
  have he : P.filter (fun x => T<(degree P x:ℝ)) =
      P.filter (fun x => ¬(degree P x:ℝ)≤T) := by
    ext x
    simp [not_le]
  rw [he,card_filter_add_card_filter_not]

/-- A real threshold may be used without rounding the integer count. -/
theorem removed_bound (P : Finset G) (T : ℝ) :
    T*((removed P T).card:ℝ)≤((collisions P 2).card:ℝ) := by
  calc
    _ = ∑ _x ∈ removed P T, T := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ removed P T, (degree P x:ℝ) :=
      sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ P, (degree P x:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [← Nat.cast_sum,degree_sum]

def includeTuple {P Q : Finset G} (h : P⊆Q) {m : ℕ} (a : Fin m → ↥P) :
    Fin m → ↥Q := fun i => ⟨a i,h (a i).property⟩

theorem includeTuple_injective {P Q : Finset G} (h : P⊆Q) {m : ℕ} :
    Function.Injective (includeTuple h (m := m)) := by
  intro a b hab
  funext i
  apply Subtype.ext
  exact congrArg (fun t : Fin m → ↥Q => (t i:G)) hab

def includePair {P Q : Finset G} (h : P⊆Q) {m : ℕ}
    (a : (Fin m → ↥P) × (Fin m → ↥P)) :
    (Fin m → ↥Q) × (Fin m → ↥Q) := (includeTuple h a.1,includeTuple h a.2)

theorem includePair_injective {P Q : Finset G} (h : P⊆Q) {m : ℕ} :
    Function.Injective (includePair h (m := m)) := by
  intro a b hab
  apply Prod.ext
  · exact includeTuple_injective h (congrArg Prod.fst hab)
  · exact includeTuple_injective h (congrArg Prod.snd hab)

theorem collision_mono {P Q : Finset G} (h : P⊆Q) (m : ℕ) :
    (collisions P m).card≤(collisions Q m).card := by
  apply card_le_card_of_injOn (includePair h)
  · intro a ha
    have hm := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,hm⟩
  · exact (includePair_injective h).injOn

theorem degree_mono {P Q : Finset G} (h : P⊆Q) (x : G) :
    degree P x≤degree Q x := by
  unfold degree
  apply card_le_card_of_injOn (includePair h)
  · intro a ha
    obtain ⟨hc,hx⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩,hx⟩
  · exact (includePair_injective h).injOn

theorem kept_degree (P : Finset G) (T : ℝ) (x : G) (hx : x∈kept P T) :
    (degree (kept P T) x:ℝ)≤T :=
  (show (degree (kept P T) x:ℝ)≤(degree P x:ℝ) by exact_mod_cast degree_mono (kept_subset P T) x).trans
    (mem_filter.mp hx).2

def symmetric (P : Finset G) : Prop := ∀ x∈P, -x∈P

def negateTuple (P : Finset G) (h : symmetric P) {m : ℕ} (a : Fin m → ↥P) :
    Fin m → ↥P := fun i => ⟨-(a i:G),h _ (a i).property⟩

@[simp] theorem negateTuple_twice (P : Finset G) (h : symmetric P) {m : ℕ}
    (a : Fin m → ↥P) : negateTuple P h (negateTuple P h a)=a := by
  funext i
  apply Subtype.ext
  simp [negateTuple]

@[simp] theorem negateTuple_read (P : Finset G) (h : symmetric P) {m : ℕ} (a : Fin m → ↥P) :
    readSum P (negateTuple P h a)= -readSum P a := by
  simp [readSum,negateTuple,sum_neg_distrib]

def negatePairEquiv (P : Finset G) (h : symmetric P) (m : ℕ) :
    ((Fin m → ↥P) × (Fin m → ↥P)) ≃ ((Fin m → ↥P) × (Fin m → ↥P)) where
  toFun a := (negateTuple P h a.1,negateTuple P h a.2)
  invFun a := (negateTuple P h a.1,negateTuple P h a.2)
  left_inv a := by simp
  right_inv a := by simp

theorem degree_neg (P : Finset G) (h : symmetric P) (x : G) :
    degree P (-x)=degree P x := by
  unfold degree
  apply card_equiv (negatePairEquiv P h 2)
  intro a
  simp only [collisions,mem_filter,mem_univ,true_and,negatePairEquiv,Equiv.coe_fn_mk,
    negateTuple_read,neg_inj]
  change (readSum P a.1=readSum P a.2 ∧ (a.1 0:G) = -x) ↔
    (readSum P a.1=readSum P a.2 ∧ -(a.1 0:G) = x)
  rw [neg_eq_iff_eq_neg]

theorem kept_symmetric (P : Finset G) (h : symmetric P) (T : ℝ) :
    symmetric (kept P T) := by
  intro x hx
  obtain ⟨hp,hd⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h x hp,by rwa [degree_neg P h x]⟩

/-- E4 cubed is bounded by |P| squared times E8: two successive
log-convexity inequalities suffice. -/
theorem fourth_eighth (P : Finset G) :
    ((collisions P 2).card:ℝ)^3≤(P.card:ℝ)^2*((collisions P 4).card:ℝ) := by
  let s : Finset (AddChar G ℂ) := univ
  let f : AddChar G ℂ → ℝ := fun χ => ‖rawFourier P χ‖^2
  have hf : ∀ χ∈s, 0≤f χ := fun _ _ => sq_nonneg _
  have h1 := moment_log_convex s f hf 1
  have h2 := moment_log_convex s f hf 2
  change moment univ (fun χ : AddChar G ℂ => ‖rawFourier P χ‖^2) 2^2 ≤
    moment univ (fun χ : AddChar G ℂ => ‖rawFourier P χ‖^2) 1 *
    moment univ (fun χ : AddChar G ℂ => ‖rawFourier P χ‖^2) 3 at h1
  change moment univ (fun χ : AddChar G ℂ => ‖rawFourier P χ‖^2) 3^2 ≤
    moment univ (fun χ : AddChar G ℂ => ‖rawFourier P χ‖^2) 2 *
    moment univ (fun χ : AddChar G ℂ => ‖rawFourier P χ‖^2) 4 at h2
  simp only [fourier_moment_eq, one_collision] at h1 h2
  let N : ℝ := Fintype.card G
  let E : ℕ → ℝ := fun m => (collisions P m).card
  let M : ℝ := P.card
  have hN : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have h12 : E 2^2≤M*E 3 := by
    change (N*E 2)^2≤(N*M)*(N*E 3) at h1
    apply le_of_mul_le_mul_left _ (pow_pos hN 2)
    calc
      _ = (N*E 2)^2 := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have h23 : E 3^2≤E 2*E 4 := by
    change (N*E 3)^2≤(N*E 2)*(N*E 4) at h2
    apply le_of_mul_le_mul_left _ (pow_pos hN 2)
    calc
      _ = (N*E 3)^2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have hE : ∀ j, 0≤E j := fun _ => by dsimp [E]; positivity
  change E 2^3≤M^2*E 4
  by_cases hzero : E 2=0
  · rw [hzero,zero_pow (by decide : 3≠0)]
    exact mul_nonneg (sq_nonneg _) (hE 4)
  · have hpos : 0<E 2 := lt_of_le_of_ne (hE 2) (Ne.symm hzero)
    have hh := pow_le_pow_left₀ (sq_nonneg (E 2)) h12 2
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (E 2^2)^2 := by ring
      _ ≤ (M*E 3)^2 := hh
      _ = M^2*E 3^2 := by ring
      _ ≤ M^2*(E 2*E 4) := mul_le_mul_of_nonneg_left h23 (sq_nonneg _)
      _ = _ := by ring

/-- An explicit threshold gives a 90% retained set from a verified
fourth-energy upper bound. -/
theorem retain_nine_tenths (P : Finset G) {T U : ℝ}
    (hT : 0<T) (hE : ((collisions P 2).card:ℝ)≤U)
    (hbudget : 10*U≤T*(P.card:ℝ)) :
    9*P.card≤10*(kept P T).card := by
  have hrem := (removed_bound P T).trans hE
  have h : 10*((removed P T).card:ℝ)≤(P.card:ℝ) := by
    apply le_of_mul_le_mul_left _ hT
    nlinarith only [hrem,hbudget]
  have hn : 10*(removed P T).card≤P.card := by exact_mod_cast h
  have hs := split_card P T
  omega

theorem major_kept_is_half (P Q : Finset G) (T : ℝ)
    (hkeep : 9*P.card≤10*(kept P T).card)
    (hmajor : 3*(kept P T).card≤5*Q.card) : P.card≤2*Q.card := by omega

end General

section Spectrum
open TernarySpectrumQuotient QuotientDensityCeiling FourierRemoval RobustSpectrumEnergy
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "V" => (ι → K)

theorem frequency_neg_apply (x y : V) : frequency (-x) y=conj (frequency x y) := by
  rw [frequency_symm (-x) y,frequency_symm x y,AddChar.map_neg_eq_conj]

theorem fourier_neg (A : Finset V) (x : V) :
    fourier A (frequency (-x))=conj (fourier A (frequency x)) := by
  unfold fourier
  rw [map_div₀,map_sum]
  simp only [frequency_neg_apply,Complex.conj_natCast]

theorem vectorSpectrum_symmetric (A : Finset V) : symmetric (vectorSpectrum A) := by
  intro x hx
  rw [mem_vectorSpectrum] at hx ⊢
  have hne := (mem_erase.mp (mem_filter.mp hx).1).1
  have hlarge := (mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
  · intro he
    have hx0 := frequency_injective (he.trans frequency_zero.symm)
    have hxzero : x=0 := neg_eq_zero.mp hx0
    exact hne (by rw [hxzero,frequency_zero])
  · rw [fourier_neg,Complex.norm_conj]
    exact hlarge

/-- A retained spectrum has bounded degree, the original cardinality
retention, E8 monotonicity, and the robust E4 lower bound in exactly
the same addresses. -/
theorem trim_source (A : Finset V) (hρ : 0<density A) {T U : ℝ}
    (hT : 0<T) (hE : ((collisions (vectorSpectrum A) 2).card:ℝ)≤U)
    (hbudget : 10*U≤T*((vectorSpectrum A).card:ℝ)) :
    let D := vectorSpectrum A
    let P := kept D T
    P⊆D ∧ symmetric P ∧ 9*D.card≤10*P.card ∧
    (∀ x∈P,(degree P x:ℝ)≤T) ∧
    (collisions P 4).card≤(collisions D 4).card ∧
    ∀ Q : Finset V, Q⊆P → 3*P.card≤5*Q.card →
      density A^5*(D.card:ℝ)^4/4096≤((collisions Q 2).card:ℝ) := by
  dsimp only
  have hkeep := retain_nine_tenths (vectorSpectrum A) hT hE hbudget
  refine ⟨kept_subset _ _,kept_symmetric _ (vectorSpectrum_symmetric A) _,hkeep,
    kept_degree _ _,collision_mono (kept_subset _ _) 4,?_⟩
  intro Q hQ hmajor
  exact major_subset_lower A Q hρ (hQ.trans (kept_subset _ _))
    (major_kept_is_half (vectorSpectrum A) Q T hkeep hmajor)

end Spectrum

#print axioms degree_sum
#print axioms collision_mono
#print axioms fourth_eighth
#print axioms retain_nine_tenths
#print axioms vectorSpectrum_symmetric
#print axioms trim_source
end SpectrumPopularityTrim
