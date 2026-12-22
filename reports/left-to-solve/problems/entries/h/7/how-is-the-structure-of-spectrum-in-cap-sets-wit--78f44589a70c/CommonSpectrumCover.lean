import SpectrumPieceExtraction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Distinct-point popularity refinement for Bateman–Katz Theorem 7.1.
Each covered point is assigned one original block, center and offset.
The common offset set is an original K_j; no arbitrary subsetting
of a small-span set is required. -/

namespace CommonSpectrumCover

open Finset SpectrumPieceExtraction

variable {J G : Type*} [AddCommGroup G] [DecidableEq G]

def frequency (I : Finset J) (K : J → Finset G) (q : G) : Finset J :=
  I.filter (fun j => q ∈ K j)

theorem common_cover (I : Finset J) (P pool : Finset G)
    (K X : J → Finset G) (owner : G → J) (center offset : G → G)
    {U t : ℕ} (hI : I.Nonempty)
    (hK : ∀ j ∈ I, K j ⊆ pool)
    (hX : ∀ j ∈ I, (X j).card ≤ U)
    (hw : ∀ p ∈ P, owner p ∈ I ∧ center p ∈ X (owner p) ∧
      offset p ∈ K (owner p) ∧ p = center p + offset p) :
    ∃ j ∈ I, ∃ D ⊆ P,
      (∀ p ∈ D, offset p ∈ K j ∧ center p ∈ I.biUnion X ∧ p = center p + offset p) ∧
      D ⊆ (I.biUnion X).biUnion (fun x => shift x (K j)) ∧
      t * (P.card - pool.card * ((t-1)*U)) ≤ I.card * D.card := by
  let freq := frequency I K
  let F := P.filter (fun p => t ≤ (freq (offset p)).card)
  let R := P.filter (fun p => (freq (offset p)).card < t)
  have fiberBound (q : G) : (P.filter (fun p => offset p = q)).card ≤ (freq q).card * U := by
    have hs : P.filter (fun p => offset p = q) ⊆
        (freq q).biUnion (fun i => shift q (X i)) := by
      intro p hp
      obtain ⟨hpP, hq⟩ := mem_filter.mp hp
      obtain ⟨hi, hx, hk, hrel⟩ := hw p hpP
      refine mem_biUnion.mpr ⟨owner p, mem_filter.mpr ⟨hi, by simpa [hq] using hk⟩, ?_⟩
      have hrecover : p - q = center p := calc
        _ = (center p + offset p) - q := congrArg (fun z => z-q) hrel
        _ = _ := by simp [hq]
      rw [mem_shift, hrecover]
      exact hx
    exact (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ fun i hi => by
      rw [card_shift]
      exact hX i (mem_filter.mp hi).1)
  let low := pool.filter (fun q => (freq q).card < t)
  have hR : R ⊆ low.biUnion (fun q => P.filter (fun p => offset p = q)) := by
    intro p hp
    obtain ⟨hpP, hpLow⟩ := mem_filter.mp hp
    obtain ⟨hi, _, hk, _⟩ := hw p hpP
    exact mem_biUnion.mpr ⟨offset p, mem_filter.mpr ⟨hK _ hi hk, hpLow⟩,
      mem_filter.mpr ⟨hpP,rfl⟩⟩
  have hRcard : R.card ≤ pool.card * ((t-1)*U) := by
    calc
      _ ≤ (low.biUnion (fun q => P.filter (fun p => offset p = q))).card := card_le_card hR
      _ ≤ low.card * ((t-1)*U) := card_biUnion_le_card_mul _ _ _ (by
        intro q hq
        have hlt := (mem_filter.mp hq).2
        exact (fiberBound q).trans (Nat.mul_le_mul_right U (by omega)))
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hcover : F ∪ R = P := by
    ext p
    simp only [F,R,mem_union,mem_filter]
    by_cases hp : p ∈ P <;> simp [hp]; omega
  have hFr : P.card - pool.card * ((t-1)*U) ≤ F.card := by
    have h := card_union_le F R
    rw [hcover] at h
    omega
  let D (j : J) := F.filter (fun p => offset p ∈ K j)
  have hdouble : (∑ p ∈ F, (freq (offset p)).card) = ∑ j ∈ I, (D j).card := by
    simp only [freq, frequency, D, Finset.card_filter]
    exact Finset.sum_comm
  have hsum : t*F.card ≤ ∑ j ∈ I, (D j).card := by
    rw [← hdouble]
    calc
      _ = ∑ _p ∈ F, t := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ F, (freq (offset p)).card :=
        sum_le_sum fun p hp => (mem_filter.mp hp).2
  obtain ⟨j,hj,hmax⟩ := exists_max_image I (fun i => (D i).card) hI
  have hsum2 : (∑ i ∈ I, (D i).card) ≤ I.card * (D j).card := calc
    _ ≤ ∑ _i ∈ I, (D j).card := sum_le_sum fun i hi => hmax i hi
    _ = _ := by simp
  have hDP : D j ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
  have he (p : G) (hp : p ∈ D j) :
      offset p ∈ K j ∧ center p ∈ I.biUnion X ∧ p = center p + offset p := by
    obtain ⟨hi,hx,_,hr⟩ := hw p (hDP hp)
    exact ⟨(mem_filter.mp hp).2, mem_biUnion.mpr ⟨owner p,hi,hx⟩,hr⟩
  refine ⟨j,hj,D j,hDP,he,?_, (Nat.mul_le_mul_left t hFr).trans (hsum.trans hsum2)⟩
  intro p hp
  obtain ⟨ho,hx,hrel⟩ := he p hp
  refine mem_biUnion.mpr ⟨center p,hx,?_⟩
  have hrecover : p - center p = offset p := calc
    _ = (center p + offset p) - center p := congrArg (fun z => z-center p) hrel
    _ = _ := by simp
  rw [mem_shift,hrecover]
  exact ho

#print axioms common_cover

/-- Explicit rounding avoids treating a representation count as covered mass.
    The square of the original distinct mass is paid for by the actual
    pool, the center budget per block, the number of blocks and the
    distinct points fitting one original offset set. -/
theorem common_cover_mass (I : Finset J) (P pool : Finset G)
    (K X : J → Finset G) (owner : G → J) (center offset : G → G)
    {U : ℕ} (hI : I.Nonempty) (hU : 0 < U) (hu : pool.Nonempty)
    (hK : ∀ j ∈ I, K j ⊆ pool)
    (hX : ∀ j ∈ I, (X j).card ≤ U)
    (hw : ∀ p ∈ P, owner p ∈ I ∧ center p ∈ X (owner p) ∧
      offset p ∈ K (owner p) ∧ p = center p + offset p) :
    ∃ j ∈ I, ∃ D ⊆ P,
      (∀ p ∈ D, offset p ∈ K j ∧ center p ∈ I.biUnion X ∧ p = center p + offset p) ∧
      D ⊆ (I.biUnion X).biUnion (fun x => shift x (K j)) ∧
      P.card^2 ≤ 4*pool.card*U*I.card*D.card := by
  let b := 2*pool.card*U
  let t := P.card / b + 1
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) (card_pos.mpr hu)) hU
  have ht : P.card ≤ b*t := by
    have hmod := Nat.mod_lt P.card hb
    have hdiv := Nat.mod_add_div P.card b
    dsimp [t]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hloss : 2*(pool.card*((t-1)*U)) ≤ P.card := calc
    _ = (P.card / b)*b := by simp [t,b]; ring
    _ ≤ _ := Nat.div_mul_le_self _ _
  obtain ⟨j,hj,D,hD,he,hcover,hgain⟩ := common_cover I P pool K X owner center offset
    (t := t) hI hK hX hw
  refine ⟨j,hj,D,hD,he,hcover,?_⟩
  have hgood : P.card ≤ 2*(P.card - pool.card*((t-1)*U)) := by omega
  calc
    _ = P.card*P.card := by ring
    _ ≤ (b*t)*(2*(P.card - pool.card*((t-1)*U))) := Nat.mul_le_mul ht hgood
    _ = (2*b)*(t*(P.card - pool.card*((t-1)*U))) := by ring
    _ ≤ (2*b)*(I.card*D.card) := Nat.mul_le_mul_left _ hgain
    _ = _ := by dsimp [b]; ring

#print axioms common_cover_mass

/-- Start from the actual cover, not an additional choice of representations. -/
theorem from_block_cover (I : Finset J) (P pool : Finset G) (K X : J → Finset G)
    {U : ℕ} (hI : I.Nonempty) (hU : 0 < U) (hu : pool.Nonempty)
    (hK : ∀ j ∈ I, K j ⊆ pool)
    (hX : ∀ j ∈ I, (X j).card ≤ U)
    (hc : P ⊆ I.biUnion (fun j => (X j).biUnion (fun x => shift x (K j)))) :
    ∃ j ∈ I, ∃ D ⊆ P,
      D ⊆ (I.biUnion X).biUnion (fun x => shift x (K j)) ∧
      P.card^2 ≤ 4*pool.card*U*I.card*D.card := by
  classical
  have hw : ∀ p : G, ∃ j x q, p ∈ P →
      j ∈ I ∧ x ∈ X j ∧ q ∈ K j ∧ p = x+q := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨j,hj,hjP⟩ := mem_biUnion.mp (hc hp)
      obtain ⟨x,hx,hxp⟩ := mem_biUnion.mp hjP
      exact ⟨j,x,p-x,fun _ => ⟨hj,hx,mem_shift.mp hxp,by simp [add_comm x]⟩⟩
    · obtain ⟨j,_⟩ := hI
      exact ⟨j,0,0,fun h => (hp h).elim⟩
  choose owner center offset hw using hw
  obtain ⟨j,hj,D,hD,_,hcover,hsize⟩ :=
    common_cover_mass I P pool K X owner center offset hI hU hu hK hX hw
  exact ⟨j,hj,D,hD,hcover,hsize⟩

#print axioms from_block_cover

/-- When the source scale envelopes hold, the selected set still covers
    on the N^3 scale. Only the explicit constant/loss factor grows. -/
theorem mass_scale {N B p k U M d : ℕ} (hN : 0 < N)
    (hp : N^3 ≤ B*p) (hk : k ≤ B*N) (hMU : U*M ≤ B*N^2)
    (h : p^2 ≤ 4*k*U*M*d) : N^3 ≤ 4*B^4*d := by
  have hprod : 4*k*U*M*d ≤ 4*B^2*N^3*d := calc
    _ = 4*k*(U*M)*d := by ring
    _ ≤ 4*(B*N)*(B*N^2)*d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hMU)
    _ = _ := by ring
  have hh : N^3 * N^3 ≤ N^3 * (4*B^4*d) := calc
    _ ≤ (B*p)*(B*p) := Nat.mul_le_mul hp hp
    _ = B^2*p^2 := by ring
    _ ≤ B^2*(4*B^2*N^3*d) := Nat.mul_le_mul_left _ (h.trans hprod)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos hN)

#print axioms mass_scale

end CommonSpectrumCover
