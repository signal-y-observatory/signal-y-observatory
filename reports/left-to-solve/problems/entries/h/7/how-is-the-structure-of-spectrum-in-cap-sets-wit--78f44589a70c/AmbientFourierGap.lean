import ConcreteFourierGap
import QuotientDrawWitnesses
import ProjectedStallBudget

/-! Ambient source data suffice for the finite Fourier contradiction.
Separate survival and raw energy estimates from the checked sampling argument. -/

open Module ConcreteFourierGap TwoDrawFamilyBridge TwoListSpanSampling RetainedFiberInputs
open scoped Classical BigOperators
noncomputable section

namespace AmbientFourierGap
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {U V E I : Type*} [AddCommGroup U] [Fintype U] [AddCommGroup V] [Fintype V]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype E]
  [Fintype I] [Nonempty I]

private theorem average_le (f : U → ℝ) (b : ℝ) (hf : ∀ u, f u ≤ b) :
    (∑ u, f u) / (Fintype.card U : ℝ) ≤ b := by
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hU).2
  simpa [nsmul_eq_mul, mul_comm] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset U)) (fun u _ => hf u))

theorem ambient_gap (H : Submodule K E) (S : Finset E) (d L m : ℕ)
    (A : U → Finset V) (R : Finset U)
    (φ : (E ⧸ H) ↪ AddChar V ℂ) (φzero : φ 0 = 0)
    (e : E ↪ (AddChar V ℂ × AddChar U ℂ)) (he : ∀ x, (e x).1 = φ (H.mkQ x))
    (piece : E → Finset E)
    {t s q η lo hi B δ : ℝ}
    (ht : 4 ≤ t) (hd : (d : ℝ) ≤ t ^ 4) (hL : 0 < L)
    (hsparse : ∀ W : Submodule K E, (S.filter (· ∈ W)).card ≤ finrank K W * L)
    (hroom : ((((finrank K H + 1) * L : ℕ) : ℝ) *
      ((d : ℝ) + 1 + (((d + d + finrank K H) * L : ℕ) : ℝ) * t ^ 7) ≤
        ((S.card - finrank K H * L : ℕ) : ℝ)))
    (hsize : ∀ a ∈ S, m ≤ (piece a).card)
    (hlabel : ∀ a ∈ S, ∀ x ∈ piece a, H.mkQ x = H.mkQ a)
    (hcoeff : ∀ a ∈ S, ∀ x ∈ piece a,
      s ≤ ‖SpanFiberEnergy.globalCoeff (ambientSize U V) (chart A) (e x).2 (e x).1‖)
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hq : 0 < q)
    (hlo : 0 < lo) (hhi₀ : 0 < hi) (hhi : hi < 1)
    (hlow : ∀ u ∈ R, lo ≤ density (A u)) (hhigh : ∀ u, density (A u) ≤ hi)
    (hbad : ∀ u ∉ R, A u = ∅)
    (hB : q * hi < B)
    (henergy : ∀ J ⊆ QuotientOffsetPool.pool H.mkQ S, J.card = d → ∀ u ∈ R,
      spectrumMass (A u) ((labels φ (Finset.univ.erase 0) J).erase 0) ≤ B)
    (hpoint : ∀ u ∈ R, ∀ x : E ⧸ H, x ≠ 0 →
      ‖FourierRemoval.fourier (A u) (φ x)‖ ^ 2 ≤ δ * (lo * (1 - hi)))
    (hincidence : q * hi + η * (B - q * hi) ≤ ((d : ℝ) * (m : ℝ)) * s ^ 2)
    (hprod : 1 / t ^ 9 ≤ η * q)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / t ^ 17)
    (hdiag : (B / (lo * (1 - hi))) / (Fintype.card I : ℝ) ≤ 1 / t ^ 20) : False := by
  let Q := QuotientOffsetPool.pool H.mkQ S
  let Ω : Finset (E ⧸ H) := Finset.univ.erase 0
  let D := B / (lo * (1 - hi))
  have hb₀ : 0 ≤ B := le_of_lt ((mul_pos hq hhi₀).trans hB)
  have hfloor : 0 < lo * (1 - hi) := mul_pos hlo (sub_pos.mpr hhi)
  have hD₀ : 0 ≤ D := div_nonneg hb₀ hfloor.le
  obtain ⟨hn, hp, hcap⟩ := ProjectedStallBudget.projected_budget H S d L
    (by linarith : 0 < t) hL hsparse hroom
  obtain ⟨r, -, hWitness⟩ := QuotientDrawWitnesses.sampled_witnesses H.mkQ S piece
    (fun x => s ≤ ‖SpanFiberEnergy.globalCoeff (ambientSize U V) (chart A) (e x).2 (e x).1‖)
    m hsize hlabel hcoeff
  have hnonzero : ∀ x : E ⧸ H, x ≠ 0 → φ x ≠ 0 := fun x hx h =>
    hx (φ.injective (h.trans φzero.symm))
  have hspan (J : Finset (E ⧸ H)) (hJ : 0 < sampleLaw Q d (start : State K (E ⧸ H)) J)
      (u : U) : spectrumMass (A u) ((labels φ Ω J).erase 0) ≤ B := by
    obtain ⟨hj, hcard⟩ := QuotientDrawWitnesses.support Q J d hJ
    by_cases hu : u ∈ R
    · exact henergy J hj hcard u hu
    · simpa [hbad u hu, spectrumMass, FourierRemoval.fourier] using hb₀
  have hgood (J : Finset (E ⧸ H)) (hJ : 0 < sampleLaw Q d (start : State K (E ⧸ H)) J) :
      (Fintype.card U : ℝ) * η ≤ ((good A R (labels φ Ω J) q).card : ℝ) := by
    let P := J.biUnion (fun y => piece (r y))
    obtain ⟨hcard, hw⟩ := hWitness d J hJ
    have hp' : P.map e ⊆ (labels φ Ω J).erase 0 ×ˢ Finset.univ := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨_, _, hnz, hspan⟩ := hw x hx
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
      · rw [he]
        exact hnonzero _ hnz
      · exact Finset.mem_map.mpr ⟨H.mkQ x, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩, hspan⟩, (he x).symm⟩
    have hl' : ∀ p ∈ P.map e,
        s ≤ ‖SpanFiberEnergy.globalCoeff (ambientSize U V) (chart A) p.2 p.1‖ := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      exact (hw x hx).1
    have hcard' : (d : ℝ) * (m : ℝ) ≤ ((P.map e).card : ℝ) := by
      rw [Finset.card_map]
      exact_mod_cast hcard
    refine ((le_div_iff₀ (sub_pos.mpr hB)).2 ?_).trans
      (good_count A R (labels φ Ω J) (P.map e) hp' hs hq hlo hhi₀ hhi hB hlow hhigh hbad
        (hspan J hJ) hl')
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      have hu := hincidence.trans (mul_le_mul_of_nonneg_right hcard' (sq_nonneg s))
      linarith) (Nat.cast_nonneg _)
  have hw : ∀ x ∈ Ω, avgWeight φ A x ≤ δ := by
    intro x hx
    unfold avgWeight
    apply average_le
    intro u
    by_cases hu : u ∈ R
    · have hx₀ := hnonzero x (Finset.mem_erase.mp hx).1
      have heq : RetainedOverlapLower.weight (A u) (φ x) = normalized (A u) {φ x} := by
        simpa only [Finset.sum_singleton] using RetainedOverlapLower.sum_weight (A u) {φ x}
      rw [heq]
      have hh : spectrumMass (A u) (({φ x} : Finset (AddChar V ℂ)).erase 0) ≤ δ * (lo * (1 - hi)) := by
        simpa [spectrumMass, Ne.symm hx₀] using hpoint u hu x (Finset.mem_erase.mp hx).1
      exact (normalized_cap (A u) _ hlo hhi (hlow u hu) (hhigh u)
        (mul_nonneg hδ₀ hfloor.le) hh).trans_eq (mul_div_cancel_right₀ δ hfloor.ne')
    · simpa [RetainedOverlapLower.weight, hbad u hu, FourierRemoval.fourier] using hδ₀
  have hself (J : Finset (E ⧸ H)) (hJ : 0 < sampleLaw Q d (start : State K (E ⧸ H)) J) :
      FourierOverlapPayoff.payoff Ω (avgWeight φ A) J J ≤ D := by
    rw [payoff_as_fibers]
    simp_rw [Finset.inter_self]
    apply average_le
    intro u
    by_cases hu : u ∈ R
    · exact normalized_cap (A u) _ hlo hhi (hlow u hu) (hhigh u) hb₀ (hspan J hJ u)
    · simpa [hbad u hu, normalized, spectrumMass, FourierRemoval.fourier] using hD₀
  exact concrete_gap_on_support (I := I) φ A R Ω Q d _ (by simp [Ω])
    hn hcap hη hq.le hgood hw hself ht hd hp hδ₀ hδ hdiag hprod

#print axioms ambient_gap
end AmbientFourierGap
