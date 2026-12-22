import SurvivingDrawStall
import QuotientDrawWitnesses

/-! Use one surviving pool for both the conditional stall bound and the
distinct Fourier witnesses in each supported draw. -/

open Module TwoListSpanSampling TwoDrawFamilyBridge
open scoped Classical BigOperators
noncomputable section

namespace SurvivingDrawWitnesses

variable {G U K E : Type*} [AddCommGroup G] [Fintype G]
  [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

set_option maxHeartbeats 1200000 in
theorem draws_after_deletion (H : Submodule K E) (A : Finset G)
    (loc : G → U) (R : Finset U) (χ : E ↪ AddChar G ℂ)
    (I : Finset E) (piece : E → Finset E) (m L d : ℕ)
    {s δ t : ℝ} (ht : 0 < t) (hL : 0 < L) (hs : 0 < s) (hmpos : 0 < m) (hdpos : 0 < d)
    (hmass : OriginalFiberDeficit.originalDensity
      (BadFiberSpectralSurvival.removed A loc R) ≤ δ)
    (hdis : (I : Set E).PairwiseDisjoint piece)
    (hsize : ∀ i ∈ I, 2 * m ≤ (piece i).card)
    (hlarge : ∀ i ∈ I, ∀ x ∈ piece i, 2 * s ≤ ‖FourierRemoval.fourier A (χ x)‖)
    (hsparse : ∀ W : Submodule K E, H ≤ W → finrank K W ≤ d + d + finrank K H →
      (I.filter (· ∈ W)).card ≤ finrank K W * L)
    (hlabel : ∀ i ∈ I, ∀ x ∈ piece i, H.mkQ x = H.mkQ i)
    (hroom : ((((finrank K H + 1) * L : ℕ) : ℝ) *
      ((d : ℝ) + 1 + (((d + d + finrank K H) * L : ℕ) : ℝ) * t ^ 7) ≤
      (I.card : ℝ) - δ / ((m : ℝ) * s ^ 2) - ((finrank K H * L : ℕ) : ℝ))) :
    ∃ J ⊆ I,
      let Q := QuotientOffsetPool.pool H.mkQ J
      d < Q.card ∧
      (((d + d + finrank K H) * L : ℕ) : ℝ) / ((Q.card - d : ℕ) : ℝ) ≤ 1 / t ^ 7 ∧
      (∀ W : Submodule K (E ⧸ H), finrank K W ≤ d + d →
        (Q.filter (· ∈ W)).card ≤ (d + d + finrank K H) * L) ∧
      (∀ st : State K (E ⧸ H), st.used ⊆ Q → st.used.card ≤ d →
        finrank K st.accumulated ≤ d + d →
        ∑ x ∈ SpanRankStep.stalled st.accumulated Q st.used, weight Q st x ≤ 1 / t ^ 7) ∧
      ∃ r : (E ⧸ H) → E,
        (∀ q ∈ Q, r q ∈ J ∧ H.mkQ (r q) = q) ∧
        ∀ D : Finset (E ⧸ H), 0 < sampleLaw Q d (start : State K (E ⧸ H)) D →
          let P := D.biUnion (fun q => BadFiberSpectralSurvival.survivors A loc R χ (piece (r q)) s)
          d * m ≤ P.card ∧ ∀ x ∈ P,
            s < ‖FourierRemoval.fourier (BadFiberSpectralSurvival.retained A loc R) (χ x)‖ ∧
            H.mkQ x ≠ 0 ∧ H.mkQ x ∈ Submodule.span K (D : Set (E ⧸ H)) ∧
            ∃ q ∈ D, H.mkQ x = q ∧ x ∈ piece (r q) := by
  obtain ⟨J, hJ, hd, hratio, hcap, hstall, hwitness⟩ :=
    SurvivingDrawStall.stall_after_deletion H A loc R χ I piece m L d
      ht hL hs hmpos hdpos hmass hdis hsize hlarge hsparse hroom
  let Q := QuotientOffsetPool.pool H.mkQ J
  let survived (i : E) := BadFiberSpectralSurvival.survivors A loc R χ (piece i) s
  have lift (q : E ⧸ H) (hq : q ∈ Q) :
      ∃ i ∈ J, H.mkQ i = q ∧ survived i ⊆ piece i ∧ m ≤ (survived i).card ∧
        ∀ x ∈ survived i,
          s < ‖FourierRemoval.fourier (BadFiberSpectralSurvival.retained A loc R) (χ x)‖ :=
    (hwitness q hq).2
  let r (q : E ⧸ H) := if hq : q ∈ Q then (lift q hq).choose else 0
  have hr (q : E ⧸ H) (hq : q ∈ Q) :
      r q ∈ J ∧ H.mkQ (r q) = q ∧ survived (r q) ⊆ piece (r q) ∧
      m ≤ (survived (r q)).card ∧ ∀ x ∈ survived (r q),
        s < ‖FourierRemoval.fourier (BadFiberSpectralSurvival.retained A loc R) (χ x)‖ := by
    simpa only [r, dif_pos hq] using (lift q hq).choose_spec
  refine ⟨J, hJ, hd, hratio, hcap, hstall, r, fun q hq => ⟨(hr q hq).1, (hr q hq).2.1⟩, ?_⟩
  intro D hD
  obtain ⟨hsub, hc⟩ := QuotientDrawWitnesses.support Q D d hD
  have hprojection (q : E ⧸ H) (hq : q ∈ D) (x : E) (hx : x ∈ survived (r q)) :
      H.mkQ x = q := by
    obtain ⟨hi, he, hsub', _, _⟩ := hr q (hsub hq)
    exact (hlabel _ (hJ hi) x (hsub' hx)).trans he
  have hdj : (D : Set (E ⧸ H)).PairwiseDisjoint (fun q => survived (r q)) := by
    intro q hq z hz hne
    exact Finset.disjoint_left.mpr fun x hx hz' =>
      hne ((hprojection q hq x hx).symm.trans (hprojection z hz x hz'))
  change d * m ≤ (D.biUnion (fun q => survived (r q))).card ∧ _
  constructor
  · rw [Finset.card_biUnion hdj, ← hc]
    calc
      _ = ∑ _ ∈ D, m := (Finset.sum_const_nat (m := m) (fun _ _ => rfl)).symm
      _ ≤ _ := Finset.sum_le_sum fun q hq => (hr q (hsub hq)).2.2.2.1
  · intro x hx
    obtain ⟨q, hq, hp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_, _, hinside, _, hlarge'⟩ := hr q (hsub hq)
    have he := hprojection q hq x hp
    refine ⟨hlarge' x hp, ?_, ?_, q, hq, he, hinside hp⟩
    · rw [he]
      exact (hwitness q (hsub hq)).1
    · rw [he]
      exact Submodule.subset_span hq

#print axioms draws_after_deletion
end SurvivingDrawWitnesses
