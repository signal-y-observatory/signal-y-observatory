import CapSizeScreen
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

namespace TernaryPairCount

variable {P : Type*} [AddCommGroup P] [DecidableEq P]

def reflectAt (p x : P) : P := -p-x

/-- When all old points are paired at p, reflection at p keeps them in A. -/
theorem saturated_reflection {A : Finset P} {p : P}
    (hsat : 2 * (pairsAt A p).card = A.card) :
    ∀ x ∈ A, reflectAt p x ∈ A := by
  intro x hx
  have hxe : x ∈ endpoints A p := by
    rw [saturation_covers A p hsat]
    exact hx
  obtain ⟨s,hs,hxs⟩ := Finset.mem_biUnion.mp hxe
  obtain ⟨hsC,hsP⟩ := Finset.mem_filter.mp hs
  obtain ⟨hsA,hs2⟩ := Finset.mem_powersetCard.mp hsC
  obtain ⟨y,hxy,rfl⟩ := view_pair_at s x hs2 hxs
  have hp : -(x+y) = p := by simpa [third,Finset.sum_pair hxy] using hsP
  have he : reflectAt p x = y := by
    rw [← hp]
    unfold reflectAt
    abel
  rw [he]
  exact hsA (by simp)

/-- Two distinct complete pairings give a nonzero translation, hence a full line. -/
theorem no_two_saturated (h3 : ∀ d : P, d+d = -d) {A : Finset P}
    (hA : Cap A) (hno : A.Nonempty) {p q : P} (hpq : p ≠ q)
    (hp : 2 * (pairsAt A p).card = A.card)
    (hq : 2 * (pairsAt A q).card = A.card) : False := by
  let d := q-p
  have hd : d ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hmove (x : P) (hx : x ∈ A) : x+d ∈ A := by
    have he : reflectAt p (reflectAt q x) = x+d := by
      unfold reflectAt
      dsimp [d]
      abel
    rw [← he]
    exact saturated_reflection hp _ (saturated_reflection hq x hx)
  obtain ⟨x,hx⟩ := hno
  have hplus := hmove x hx
  have htwice := hmove (x+d) hplus
  have hminus : x-d ∈ A := by
    rw [add_assoc,h3,← sub_eq_add_neg] at htwice
    exact htwice
  apply hA x d hd
  intro y hy
  have he : y = x ∨ y = x+d ∨ y = x-d := by
    simpa only [line,Finset.mem_insert,Finset.mem_singleton] using hy
  rcases he with rfl | rfl | rfl
  · exact hx
  · exact hplus
  · exact hminus

variable [Fintype P]

/-- Uniform counts cannot saturate the pairing bound at two outside points. -/
theorem strict_uniform_bound (h3 : ∀ d : P, d+d = -d) {A : Finset P}
    (hA : Cap A) (hno : A.Nonempty) (hout : 2 ≤ (Finset.univ \ A).card)
    {k : ℕ} (huniform : ∀ p ∉ A, (completed A p).card = k) : 2*k < A.card := by
  let O := Finset.univ \ A
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < O.card by change 0 < (Finset.univ \ A).card; omega)
  have hrem : 0 < (O.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    change 0 < (Finset.univ \ A).card - 1
    omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hrem
  obtain ⟨hqp,hqO⟩ := Finset.mem_erase.mp hq
  have hnp := (Finset.mem_sdiff.mp hp).2
  have hnq := (Finset.mem_sdiff.mp hqO).2
  have hcp : (pairsAt A p).card = k := (fiber_card h3 hnp).trans (huniform p hnp)
  have hcq : (pairsAt A q).card = k := (fiber_card h3 hnq).trans (huniform q hnq)
  have hb := paired_endpoints A p
  rw [hcp] at hb
  have hne : 2*k ≠ A.card := by
    intro he
    exact no_two_saturated h3 hA hno hqp.symm (by rwa [hcp]) (by rwa [hcq])
  omega

theorem uniform27_only (h3 : ∀ d : P, d+d = -d) (hN : Fintype.card P = 27)
    {A : Finset P} (hA : Cap A) (ha : 3 ≤ A.card) (hproper : A.card < 27)
    {k : ℕ} (hk : 0 < k) (huniform : ∀ p ∉ A, (completed A p).card = k) :
    A.card = 9 ∧ k = 2 := by
  have hproper' : A.card < Fintype.card P := by rwa [hN]
  have hs := screen_of_uniform h3 hA ha hproper' hk huniform
  rw [hN] at hs
  rcases screen27_iff.mp hs with he | ⟨ha14,hk7⟩
  · exact he
  · have hno : A.Nonempty := Finset.card_pos.mp (by omega)
    have hout : 2 ≤ (Finset.univ \ A).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,hN,ha14]
      decide
    have hh := strict_uniform_bound h3 hA hno hout huniform
    omega

#print axioms saturated_reflection
#print axioms no_two_saturated
#print axioms strict_uniform_bound
#print axioms uniform27_only

end TernaryPairCount
