import SpectrumPieceExtraction
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The exact counting step in Theorem 7.1 of Bateman–Katz.
The covered spectrum, the centers and the common offsets are unchanged.
The integer B bounds all source losses; no asymptotic bound is asserted
without a corresponding hypothesis. -/

namespace SpectrumCoverBudget

open Finset SpectrumPieceExtraction

def threshold (N B : ℕ) : ℕ := N / (2 * B * B) + 1

private theorem threshold_lower (N B : ℕ) (hB : 0 < B) :
    N ≤ (2 * B * B) * threshold N B := by
  have hp : 0 < 2 * B * B := Nat.mul_pos (Nat.mul_pos (by decide) hB) hB
  have hmod := Nat.mod_lt N hp
  have hdiv := Nat.mod_add_div N (2 * B * B)
  unfold threshold
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem discarded_bound {N B s : ℕ} (hs : s ≤ B * N^2) :
    B * (2 * (s * (threshold N B - 1))) ≤ N^3 := by
  have ht : threshold N B - 1 = N / (2 * B * B) := by simp [threshold]
  rw [ht]
  calc
    _ ≤ B * (2 * ((B * N^2) * (N / (2 * B * B)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs))
    _ = N^2 * ((N / (2 * B * B)) * (2 * B * B)) := by ring
    _ ≤ N^2 * N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = N^3 := by ring

/-- The loss bound gives half the covered mass in retained pieces; every
    admitted piece uses an original center and original offset witness. -/
theorem sufficient_budget {N B d s k l : ℕ} (hN : 0 < N) (hB : 0 < B)
    (hd : N^3 ≤ B*d) (hs : s ≤ B*N^2) (hk : k ≤ B*N)
    (hbudget : d ≤ s*(threshold N B-1)+l*k) :
    N ≤ (2*B*B)*threshold N B ∧ N^2 ≤ (2*B*B)*l := by
  refine ⟨threshold_lower N B hB, ?_⟩
  have hr := (discarded_bound hs).trans hd
  have hr' : 2*(s*(threshold N B-1)) ≤ d := Nat.le_of_mul_le_mul_left hr hB
  have hret : d ≤ 2*(l*k) := by omega
  have hN3 : N^3 ≤ ((2*B*B)*l)*N := calc
    _ ≤ B*d := hd
    _ ≤ B*(2*(l*k)) := Nat.mul_le_mul_left _ hret
    _ ≤ B*(2*(l*(B*N))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk))
    _ = _ := by ring
  have hN3' : N * N^2 ≤ N * ((2*B*B)*l) := by
    calc
      _ = N^3 := by ring
      _ ≤ ((2*B*B)*l)*N := hN3
      _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left hN3' hN

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem extract_at_source_scale (C K D Δ : Finset G) (H : Set G) {N B : ℕ}
    (hN : 0 < N) (hB : 0 < B)
    (hD : D ⊆ Δ) (hK : ∀ x ∈ K, x ∈ H)
    (hc : D ⊆ C.biUnion (fun a => shift a K))
    (hd : N^3 ≤ B*D.card) (hs : C.card ≤ B*N^2) (hk : K.card ≤ B*N) :
    ∃ L ⊆ C, ∃ O : G → Finset G, ∃ R : Finset G,
      N^2 ≤ (2*B*B)*L.card ∧
      (∀ a ∈ L, N ≤ (2*B*B)*(O a).card ∧
        (∀ o ∈ O a, o ∈ H) ∧ shift a (O a) ⊆ Δ) ∧
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (shift a (O a)) (shift b (O b))) ∧
      (∀ a ∈ L, Disjoint R (shift a (O a))) ∧
      R ∪ L.biUnion (fun a => shift a (O a)) = D := by
  have hm : 0 < threshold N B := by simp [threshold]
  obtain ⟨L, hL, O, R, hpieces, hdisj, hr, hpartition, hb⟩ :=
    extract_translates C K D Δ hm hD hK hc
  obtain ⟨hmin, hcount⟩ := sufficient_budget hN hB hd hs hk hb
  refine ⟨L, hL, O, R, hcount, ?_, hdisj, hr, hpartition⟩
  intro a ha
  obtain ⟨ha1,ha2,ha3⟩ := hpieces a ha
  exact ⟨hmin.trans (Nat.mul_le_mul_left _ ha1), ha2, ha3⟩

#print axioms extract_at_source_scale

section Blocks

variable {J V : Type*} [DecidableEq V]

/-- The upper bound on the union of centers follows from disjoint blocks,
    charging overlapping centers at most once. The factor N cancels the
    difference between the two source exponents 3-alpha and 2-alpha. -/
theorem centers_from_blocks (J₀ : Finset J) (blocks centers : J → Finset V)
    (Δ : Finset V) {N Q R : ℕ} (hN : 0 < N)
    (hdisj : (J₀ : Set J).PairwiseDisjoint blocks)
    (hsub : ∀ j ∈ J₀, blocks j ⊆ Δ)
    (hlocal : ∀ j ∈ J₀, N * (centers j).card ≤ Q * (blocks j).card)
    (hΔ : Δ.card ≤ R*N^3) :
    (J₀.biUnion centers).card ≤ Q*R*N^2 := by
  have hu : J₀.biUnion blocks ⊆ Δ := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    exact hsub j hj hxj
  have hsum : N * (J₀.biUnion centers).card ≤ Q * Δ.card := calc
    _ ≤ N * (∑ j ∈ J₀, (centers j).card) :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ j ∈ J₀, N * (centers j).card := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ J₀, Q * (blocks j).card := Finset.sum_le_sum hlocal
    _ = Q * (J₀.biUnion blocks).card := by rw [Finset.card_biUnion hdisj, Finset.mul_sum]
    _ ≤ Q * Δ.card := Nat.mul_le_mul_left _ (card_le_card hu)
  have ht : N * (J₀.biUnion centers).card ≤ N * (Q*R*N^2) := calc
    _ ≤ Q * Δ.card := hsum
    _ ≤ Q * (R*N^3) := Nat.mul_le_mul_left _ hΔ
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left ht hN

#print axioms centers_from_blocks

end Blocks

end SpectrumCoverBudget
