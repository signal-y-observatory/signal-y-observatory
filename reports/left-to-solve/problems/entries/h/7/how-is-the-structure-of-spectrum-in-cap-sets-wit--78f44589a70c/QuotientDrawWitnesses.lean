import QuotientOffsetPool
import TwoDrawFamilyBridge

/-! A nonzero quotient draw retains one witnessed source piece per offset.
The draw count is a count of offsets, and coefficient multiplicity is recorded
separately by the union of the selected source pieces. -/

open TwoListSpanSampling TwoListOverlapBound TwoDrawFamilyBridge
open scoped Classical BigOperators
noncomputable section

namespace QuotientDrawWitnesses

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [AddCommGroup F] [Module K F]
  [FiniteDimensional K F]

theorem support_aux (pool target : Finset F) (d : ℕ) (s : State K F)
    (hused : s.used ⊆ pool) (h : 0 < sampleLaw pool d s target) :
    target ⊆ pool ∧ target.card = s.used.card + d := by
  induction d generalizing s with
  | zero =>
    have he : s.used = target := by
      by_contra hn
      simp [sampleLaw, draw, hn] at h
    simpa [← he] using hused
  | succ d ih =>
    change 0 < ∑ x ∈ remaining pool s, weight pool s x *
      sampleLaw pool d (advance s x) target at h
    have hn (x : F) (_ : x ∈ remaining pool s) :
        0 ≤ weight pool s x * sampleLaw pool d (advance s x) target :=
      mul_nonneg (weight_nonneg pool s x) (sampleLaw_nonneg _ _ _ _)
    obtain ⟨x, hx, hp⟩ := (Finset.sum_pos_iff_of_nonneg hn).mp h
    have hx' := Finset.mem_sdiff.mp hx
    have hp' : 0 < sampleLaw pool d (advance s x) target := by
      by_contra! hnot
      exact (not_le_of_gt hp) (mul_nonpos_of_nonneg_of_nonpos (weight_nonneg pool s x) hnot)
    have ha : (advance s x).used ⊆ pool := Finset.insert_subset hx'.1 hused
    obtain ⟨hsub, hc⟩ := ih (advance s x) ha hp'
    refine ⟨hsub, ?_⟩
    change target.card = (insert x s.used).card + d at hc
    rw [Finset.card_insert_of_notMem hx'.2] at hc
    omega

theorem support (pool target : Finset F) (d : ℕ)
    (h : 0 < sampleLaw pool d (start : State K F) target) :
    target ⊆ pool ∧ target.card = d := by
  simpa [start] using support_aux pool target d (start : State K F) (by simp [start]) h

/-- The representatives are fixed on the entire pool, independently of the draw. -/
theorem fixed_representatives (π : E →ₗ[K] F) (S : Finset E) :
    ∃ r : F → E, ∀ y ∈ QuotientOffsetPool.pool π S, r y ∈ S ∧ π (r y) = y := by
  have lift : ∀ y ∈ QuotientOffsetPool.pool π S, ∃ x ∈ S, π x = y := by
    intro y hy
    exact Finset.mem_image.mp (Finset.mem_erase.mp hy).2
  refine ⟨fun y => if hy : y ∈ QuotientOffsetPool.pool π S then (lift y hy).choose else 0, ?_⟩
  intro y hy
  simp only [dif_pos hy]
  exact (lift y hy).choose_spec

theorem sampled_witnesses (π : E →ₗ[K] F) (S : Finset E)
    (piece : E → Finset E) (ok : E → Prop) (m : ℕ)
    (hsize : ∀ a ∈ S, m ≤ (piece a).card)
    (hlabel : ∀ a ∈ S, ∀ x ∈ piece a, π x = π a)
    (hok : ∀ a ∈ S, ∀ x ∈ piece a, ok x) :
    ∃ r : F → E,
      (∀ y ∈ QuotientOffsetPool.pool π S, r y ∈ S ∧ π (r y) = y) ∧
      ∀ (d : ℕ) (J : Finset F),
        0 < sampleLaw (QuotientOffsetPool.pool π S) d (start : State K F) J →
        let P := J.biUnion (fun y => piece (r y))
        d * m ≤ P.card ∧ ∀ x ∈ P,
          ok x ∧ π x ∈ J ∧ π x ≠ 0 ∧ π x ∈ Submodule.span K (J : Set F) := by
  obtain ⟨r, hr⟩ := fixed_representatives π S
  refine ⟨r, hr, ?_⟩
  intro d J hJ
  obtain ⟨hsub, hcard⟩ := support _ J d hJ
  have hπ (y : F) (hy : y ∈ J) (x : E) (hx : x ∈ piece (r y)) :
      π x = y := (hlabel _ (hr y (hsub hy)).1 x hx).trans (hr y (hsub hy)).2
  have hd : (J : Set F).PairwiseDisjoint (fun y => piece (r y)) := by
    intro y hy z hz hn
    exact Finset.disjoint_left.mpr fun x hxy hxz =>
      hn ((hπ y hy x hxy).symm.trans (hπ z hz x hxz))
  dsimp only
  constructor
  · rw [Finset.card_biUnion hd, ← hcard]
    calc
      _ = ∑ _ ∈ J, m := (Finset.sum_const_nat (m := m) (fun _ _ => rfl)).symm
      _ ≤ _ := Finset.sum_le_sum fun y hy => hsize _ (hr y (hsub hy)).1
  · intro x hx
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.mp hx
    refine ⟨hok _ (hr y (hsub hy)).1 x hp, ?_, ?_, ?_⟩
    · rwa [hπ y hy x hp]
    · rw [hπ y hy x hp]
      exact (Finset.mem_erase.mp (hsub hy)).1
    · rw [hπ y hy x hp]
      exact Submodule.subset_span hy

#print axioms support
#print axioms fixed_representatives
#print axioms sampled_witnesses
end QuotientDrawWitnesses
