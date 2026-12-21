import TernaryPairCount
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

namespace TernaryPairCount

open scoped BigOperators

variable {P : Type*} [AddCommGroup P] [DecidableEq P]

omit [AddCommGroup P] in
theorem view_pair_at (s : Finset P) (x : P) (h : s.card = 2) (hx : x ∈ s) :
    ∃ y, x ≠ y ∧ s = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
  have he : x = a ∨ x = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  rcases he with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · refine ⟨a,hab.symm,?_⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton,or_comm]

/-- Different pairs with the same third point cannot share an endpoint. -/
theorem pairsAt_disjoint (A : Finset P) (p : P) :
    (↑(pairsAt A p) : Set (Finset P)).PairwiseDisjoint id := by
  intro s hs t ht hne
  change Disjoint s t
  obtain ⟨hsA,hst⟩ := Finset.mem_filter.mp hs
  obtain ⟨htA,htt⟩ := Finset.mem_filter.mp ht
  apply Finset.disjoint_left.mpr
  intro x hxs hxt
  obtain ⟨y,hxy,hsy⟩ := view_pair_at s x (Finset.mem_powersetCard.mp hsA).2 hxs
  obtain ⟨z,hxz,htz⟩ := view_pair_at t x (Finset.mem_powersetCard.mp htA).2 hxt
  have h1 : -(x+y) = p := by simpa [hsy,third,Finset.sum_pair hxy] using hst
  have h2 : -(x+z) = p := by simpa [htz,third,Finset.sum_pair hxz] using htt
  have hyz : y = z := add_left_cancel (neg_injective (h1.trans h2.symm))
  exact hne (by rw [hsy,htz,hyz])

def endpoints (A : Finset P) (p : P) : Finset P := (pairsAt A p).biUnion id

theorem endpoints_subset (A : Finset P) (p : P) : endpoints A p ⊆ A := by
  intro x hx
  obtain ⟨s,hs,hxs⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1 hxs

theorem endpoints_card (A : Finset P) (p : P) :
    (endpoints A p).card = 2 * (pairsAt A p).card := calc
  _ = ∑ s ∈ pairsAt A p, s.card := Finset.card_biUnion (pairsAt_disjoint A p)
  _ = ∑ _s ∈ pairsAt A p, 2 := by
    apply Finset.sum_congr rfl
    intro s hs
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
  _ = _ := by simp [Nat.mul_comm]

theorem paired_endpoints (A : Finset P) (p : P) :
    2 * (pairsAt A p).card ≤ A.card := by
  rw [← endpoints_card]
  exact Finset.card_le_card (endpoints_subset A p)

theorem saturation_covers (A : Finset P) (p : P)
    (h : 2 * (pairsAt A p).card = A.card) : endpoints A p = A := by
  apply Finset.eq_of_subset_of_card_le (endpoints_subset A p)
  rw [endpoints_card, h]

/-- Necessary numerical conditions, not an existence criterion. -/
abbrev Screen (N a k : ℕ) : Prop :=
  3 ≤ a ∧ a < N ∧ 0 < k ∧ (N-a)*k = a.choose 2 ∧ 2*k ≤ a

variable [Fintype P] in
theorem screen_of_uniform (h3 : ∀ v : P, v+v = -v) {A : Finset P} (hA : Cap A)
    (ha : 3 ≤ A.card) (hproper : A.card < Fintype.card P)
    {k : ℕ} (hk : 0 < k) (huniform : ∀ p ∉ A, (completed A p).card = k) :
    Screen (Fintype.card P) A.card k := by
  have houtside : (Finset.univ \ A).card = Fintype.card P - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have htotal := uniform_multiplicity h3 A hA k huniform
  rw [houtside] at htotal
  have hnonempty : 0 < (Finset.univ \ A).card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hnonempty
  have hpA := (Finset.mem_sdiff.mp hp).2
  have hbound := paired_endpoints A p
  rw [fiber_card h3 hpA, huniform p hpA] at hbound
  exact ⟨ha,hproper,hk,htotal,hbound⟩

theorem screen_divisibility {N a k : ℕ} (h : Screen N a k) : N-a ∣ a.choose 2 :=
  ⟨k,h.2.2.2.1.symm⟩

private theorem screen9_finite :
    ∀ (a k : Fin 9), ¬ Screen 9 a.val k.val := by decide +kernel

private theorem screen27_finite :
    ∀ (a k : Fin 27), Screen 27 a.val k.val →
      (a.val=9 ∧ k.val=2) ∨ (a.val=14 ∧ k.val=7) := by decide +kernel

theorem screen9_no_candidate {a k : ℕ} (h : Screen 9 a k) : False := by
  have ha := h.2.1
  have hk : k < 9 := by have hb := h.2.2.2.2; omega
  exact screen9_finite ⟨a,ha⟩ ⟨k,hk⟩ h

theorem screen27_candidates {a k : ℕ} (h : Screen 27 a k) :
    (a=9 ∧ k=2) ∨ (a=14 ∧ k=7) := by
  have ha := h.2.1
  have hk : k < 27 := by have hb := h.2.2.2.2; omega
  exact screen27_finite ⟨a,ha⟩ ⟨k,hk⟩ h

theorem screen27_iff {a k : ℕ} : Screen 27 a k ↔
    (a=9 ∧ k=2) ∨ (a=14 ∧ k=7) := by
  refine ⟨screen27_candidates,?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

#print axioms paired_endpoints
#print axioms saturation_covers
#print axioms screen_of_uniform
#print axioms screen9_no_candidate
#print axioms screen27_iff

end TernaryPairCount
