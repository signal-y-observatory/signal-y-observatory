import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Tactic.Abel

namespace TernaryPairCount
open scoped BigOperators

variable {P : Type*} [AddCommGroup P] [DecidableEq P] [Fintype P]

def line (p d : P) : Finset P := {p,p+d,p-d}

def Cap (A : Finset P) : Prop :=
  ∀ p d, d ≠ 0 → ¬ line p d ⊆ A

def third (s : Finset P) : P := -(∑ x ∈ s, x)

def pairsAt (A : Finset P) (p : P) : Finset (Finset P) :=
  (A.powersetCard 2).filter (fun s => third s = p)

def linesAt (p : P) : Finset (Finset P) :=
  (Finset.univ.erase (0 : P)).image (line p)

def completed (A : Finset P) (p : P) : Finset (Finset P) :=
  (linesAt p).filter (fun L => L ⊆ insert p A)

omit [Fintype P] in
theorem pair_line (h3 : ∀ v : P, v+v = -v) (x y p : P)
    (hne : x ≠ y) (hp : p = -(x+y)) :
    ∃ d : P, d ≠ 0 ∧ line p d = insert p {x,y} := by
  let d := x-p
  have hx : p+d = x := by dsimp [d]; abel
  have hy : p-d = y := calc
    p-d = (p+p)-x := by dsimp [d]; abel
    _ = -p-x := by rw [h3]
    _ = y := by rw [hp]; abel
  have hd : d ≠ 0 := by
    intro h
    rw [h, add_zero] at hx
    rw [h, sub_zero] at hy
    exact hne (hx.symm.trans hy)
  exact ⟨d, hd, by simp only [line,hx,hy]⟩

theorem third_outside (h3 : ∀ v : P, v+v = -v) {A : Finset P} (hA : Cap A)
    {s : Finset P} (hs : s ∈ A.powersetCard 2) : third s ∉ A := by
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨x,y,hne,rfl⟩ := Finset.card_eq_two.mp hcard
  have ht : third ({x,y} : Finset P) = -(x+y) := by simp [third,Finset.sum_pair hne]
  obtain ⟨d,hd,he⟩ := pair_line h3 x y (third {x,y}) hne ht
  intro hin
  apply hA (third {x,y}) d hd
  rw [he]
  exact Finset.insert_subset hin hsub

theorem insert_pairs_eq_completed (h3 : ∀ v : P, v+v = -v)
    {A : Finset P} {p : P} :
    (pairsAt A p).image (insert p) = completed A p := by
  ext L
  constructor
  · intro hL
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hpair,hthird⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hpair
    obtain ⟨x,y,hne,rfl⟩ := Finset.card_eq_two.mp hcard
    have ht : p = -(x+y) := by simpa [third,Finset.sum_pair hne] using hthird.symm
    obtain ⟨d,hd,he⟩ := pair_line h3 x y p hne ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨d,Finset.mem_erase.mpr ⟨hd,Finset.mem_univ d⟩,he⟩,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hsub hz)
  · intro hL
    obtain ⟨hl,hsub⟩ := Finset.mem_filter.mp hL
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hl
    have hd0 := (Finset.mem_erase.mp hd).1
    have hleft : p+d ≠ p := by
      intro h
      exact hd0 (add_left_cancel (h.trans (add_zero p).symm))
    have hright : p-d ≠ p := by
      intro h
      rw [sub_eq_add_neg] at h
      exact hd0 (neg_eq_zero.mp (add_left_cancel (h.trans (add_zero p).symm)))
    have hne : p+d ≠ p-d := by
      intro h
      rw [sub_eq_add_neg] at h
      have h' : d = -d := add_left_cancel h
      have hz : d+d = 0 := by
        calc
          d+d = d + -d := congrArg (fun x => d+x) h'
          _ = 0 := add_neg_cancel d
      exact hd0 (neg_eq_zero.mp ((h3 d).symm.trans hz))
    have hleftA : p+d ∈ A := by
      have h := hsub (show p+d ∈ line p d by simp [line])
      exact (Finset.mem_insert.mp h).resolve_left hleft
    have hrightA : p-d ∈ A := by
      have h := hsub (show p-d ∈ line p d by simp [line])
      exact (Finset.mem_insert.mp h).resolve_left hright
    refine Finset.mem_image.mpr ⟨{p+d,p-d},Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hleftA
        (Finset.singleton_subset_iff.mpr hrightA),Finset.card_pair_eq_two_iff.mpr hne⟩
    · calc
        third ({p+d,p-d} : Finset P) = -((p+d)+(p-d)) := by
          simp [third,Finset.sum_pair hne]
        _ = -(p+p) := by abel
        _ = p := by rw [h3,neg_neg]

theorem fiber_card (h3 : ∀ v : P, v+v = -v) {A : Finset P} {p : P}
    (hp : p ∉ A) : (pairsAt A p).card = (completed A p).card := by
  rw [← insert_pairs_eq_completed h3]
  symm
  apply Finset.card_image_of_injOn
  intro s hs t ht he
  have hno (u : Finset P) (hu : u ∈ pairsAt A p) : p ∉ u :=
    fun h => hp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).1 h)
  simpa only [Finset.erase_insert (hno s hs), Finset.erase_insert (hno t ht)] using
    congrArg (fun u : Finset P => u.erase p) he

theorem total_multiplicity (h3 : ∀ v : P, v+v = -v) (A : Finset P) (hA : Cap A) :
    ∑ p ∈ Finset.univ \ A, (completed A p).card = A.card.choose 2 := by
  symm
  calc
    A.card.choose 2 = (A.powersetCard 2).card := (Finset.card_powersetCard _ _).symm
    _ = ∑ p ∈ Finset.univ \ A, (pairsAt A p).card := by
      apply (Finset.card_eq_sum_card_fiberwise (f := third) (s := A.powersetCard 2)
        (t := Finset.univ \ A))
      intro s hs
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,third_outside h3 hA hs⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      exact fiber_card h3 (Finset.mem_sdiff.mp hp).2

theorem uniform_multiplicity (h3 : ∀ v : P, v+v = -v) (A : Finset P)
    (hA : Cap A) (k : ℕ) (hk : ∀ p ∉ A, (completed A p).card = k) :
    (Finset.univ \ A).card * k = A.card.choose 2 := by
  calc
    _ = ∑ _p ∈ Finset.univ \ A, k := by simp
    _ = ∑ p ∈ Finset.univ \ A, (completed A p).card := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (hk p (Finset.mem_sdiff.mp hp).2).symm
    _ = _ := total_multiplicity h3 A hA

#print axioms third_outside
#print axioms fiber_card
#print axioms total_multiplicity
#print axioms uniform_multiplicity

end TernaryPairCount
