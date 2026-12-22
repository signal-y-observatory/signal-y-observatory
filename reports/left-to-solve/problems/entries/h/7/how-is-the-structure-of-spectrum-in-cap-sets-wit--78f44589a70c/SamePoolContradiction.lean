import OriginalNormalizedUpper
import SurvivingDrawWitnesses

/-! Close the finite upper/lower comparison on the very same surviving
offset pool. Original structural data and finite margins remain hypotheses. -/

open Module FrequencyAnnihilator QuotientFrequencyChart OriginalSliceEnergy
open TwoListSpanSampling TwoDrawFamilyBridge FourierOverlapPayoff ConcreteFourierGap
open scoped Classical BigOperators
noncomputable section

namespace SamePoolContradiction

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι I : Type*} [Fintype ι] [Fintype I] [Nonempty I]
local notation "X" => ι → K

def ambientChar : X ↪ AddChar X ℂ :=
  ⟨fun x => charOf (Dot ι x), charOf_injective.comp (dotPair_injective ι)⟩

def coarseAt (H B : Submodule K X) (hB : IsCompl B (fineSpace H)) (x : X) : B :=
  ((splitting H B hB).symm x).1

private theorem mem_filter_any {Y : Type*} (p : Y → Prop) (dec : DecidablePred p)
    (S : Finset Y) (x : Y) : x ∈ @Finset.filter Y p dec S ↔ x ∈ S ∧ p x :=
  @Finset.mem_filter Y p dec S x

theorem retained_chart (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype (fineSpace H)] (A : Finset X) (R : Finset B) :
    sourceFibers (splitting H B hB) (BadFiberSpectralSurvival.retained A (coarseAt H B hB) R) =
      retained H B hB A R := by
  funext u
  ext v
  let σ := splitting H B hB
  have hsource (T : Finset X) :
      v ∈ sourceFibers σ T u ↔ σ (u,v) ∈ T := by
    unfold sourceFibers
    exact (mem_filter_any (fun w => σ (u,w) ∈ T)
      (fun w => @Finset.decidableMem X (Classical.decEq X) (σ (u,w)) T)
      Finset.univ v).trans (by simp only [Finset.mem_univ, true_and])
  have hret (x : X) :
      x ∈ BadFiberSpectralSurvival.retained A (coarseAt H B hB) R ↔
      x ∈ A ∧ coarseAt H B hB x ∈ R := by
    exact mem_filter_any (fun y => coarseAt H B hB y ∈ R)
      (fun y => @Finset.decidableMem B (Classical.decEq B) (coarseAt H B hB y) R) A x
  change v ∈ sourceFibers σ _ u ↔ _
  rw [hsource, hret]
  have he : coarseAt H B hB (σ (u,v)) = u := by
    simp [coarseAt, σ]
  rw [he]
  by_cases hu : u ∈ R
  · rw [retained, if_pos hu]
    change _ ↔ v ∈ sourceFibers σ A u
    rw [hsource]
    exact and_iff_left hu
  · rw [retained, if_neg hu]
    simp [hu]

set_option maxHeartbeats 1800000 in
theorem no_shared_data (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype B] [Fintype (fineSpace H)] [Fintype (X ⧸ H)]
    (A : Finset X) (R : Finset B) (S : Finset X) (piece : X → Finset X)
    (d m L budget : ℕ) {s δ t b hi τ η q : ℝ}
    (ht : 4 ≤ t) (hd : (d : ℝ) ≤ t ^ 4) (hm : 0 < m) (hdpos : 0 < d) (hL : 0 < L) (hs : 0 < s)
    (hb : 0 ≤ b) (hhi : 0 ≤ hi) (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hq : 0 < q)
    (hbudget₁ : finrank K H + 1 ≤ budget) (hbudget : finrank K H + d ≤ budget)
    (hdis : (S : Set X).PairwiseDisjoint piece)
    (hsize : ∀ i ∈ S, 2 * m ≤ (piece i).card)
    (hlarge : ∀ i ∈ S, ∀ x ∈ piece i, 2 * s ≤ ‖FourierRemoval.fourier A (ambientChar x)‖)
    (hsparse : ∀ W : Submodule K X, H ≤ W → finrank K W ≤ d + d + finrank K H →
      (S.filter (· ∈ W)).card ≤ finrank K W * L)
    (hlabel : ∀ i ∈ S, ∀ x ∈ piece i, H.mkQ x = H.mkQ i)
    (hmass : OriginalFiberDeficit.originalDensity
      (BadFiberSpectralSurvival.removed A (coarseAt H B hB) R) ≤ δ)
    (hroom : ((((finrank K H + 1) * L : ℕ) : ℝ) *
      ((d : ℝ) + 1 + (((d + d + finrank K H) * L : ℕ) : ℝ) * t ^ 7) ≤
      (S.card : ℝ) - δ / ((m : ℝ) * s ^ 2) - ((finrank K H * L : ℕ) : ℝ)))
    (hno : ∀ N : Submodule K X, finrank K (X ⧸ N) ≤ budget → ∀ x,
      affineDensity A N x ≤ QuotientDensityCeiling.density A *
        (1 + (finrank K (X ⧸ N) : ℝ) * τ))
    (hρ : 0 < QuotientDensityCeiling.density A)
    (hlo : ∀ u ∈ R, QuotientDensityCeiling.density A * (1 - b) ≤
      RetainedFiberInputs.density (retained H B hB A R u))
    (hhalf : ∀ u ∈ R, QuotientDensityCeiling.density A / 2 ≤
      RetainedFiberInputs.density (retained H B hB A R u))
    (hupper : ∀ u, RetainedFiberInputs.density (retained H B hB A R u) ≤ hi)
    (hhiHalf : hi ≤ 1 / 2)
    (hpt : 4 * QuotientDensityCeiling.density A *
      (((finrank K H + 1 : ℕ) : ℝ) * τ + b) ^ 2 ≤ 1 / t ^ 17)
    (hdiag : 4 * hi * (((finrank K H + d : ℕ) : ℝ) * τ + b) ≤
      (Fintype.card I : ℝ) / t ^ 20)
    (hposHi : 0 < hi)
    (henergy :
      let C := hi * (QuotientDensityCeiling.density A * (((finrank K H + d : ℕ) : ℝ) * τ + b))
      q * hi < C ∧ q * hi + η * (C - q * hi) ≤ ((d : ℝ) * (m : ℝ)) * s ^ 2)
    (hηq : 1 / t ^ 9 ≤ η * q) : False := by
  classical
  have ht₀ : 0 < t := by linarith
  obtain ⟨J, _, hdJ, hp, hS, _, r, _, hdraw⟩ :=
    SurvivingDrawWitnesses.draws_after_deletion H A (coarseAt H B hB) R ambientChar S piece m L d
      ht₀ hL hs hm hdpos hmass hdis hsize hlarge hsparse hlabel hroom
  let Q := QuotientOffsetPool.pool H.mkQ J
  let Ω : Finset (X ⧸ H) := Finset.univ.erase 0
  let F := retained H B hB A R
  let φ := label H B hB
  let C := hi * (QuotientDensityCeiling.density A * (((finrank K H + d : ℕ) : ℝ) * τ + b))
  let D := 4 * hi * (((finrank K H + d : ℕ) : ℝ) * τ + b)
  let σ := splitting H B hB
  let ν := bothLabels (Dot ι) σ (dotPair_injective ι)
  let T := BadFiberSpectralSurvival.retained A (coarseAt H B hB) R
  have hΩ : (0 : X ⧸ H) ∉ Ω := Finset.notMem_erase _ _
  have hcap := raw_cap_from_original H B hB A R Ω Q d budget hb hhi hτ hbudget hlo hupper hno
  have hF : sourceFibers σ T = F := retained_chart H B hB A R
  have hzero : φ 0 = 0 := by
    simpa only [φ, map_zero] using (zero_iff H B hB (0 : X)).2 H.zero_mem
  have hgood (a : Finset (X ⧸ H)) (ha : 0 < sampleLaw Q d (start : State K (X ⧸ H)) a) :
      (Fintype.card B : ℝ) * η ≤ (RetainedFiberInputs.good F R (labels φ Ω a) q).card := by
    let P := @Finset.biUnion _ _ (fun x y => Classical.propDecidable (x = y)) a
      (fun y => BadFiberSpectralSurvival.survivors A (coarseAt H B hB) R
        ambientChar (piece (r y)) s)
    obtain ⟨hct, hP⟩ := hdraw a ha
    have hmap : P.map ν ⊆ (labels φ Ω a).erase 0 ×ˢ Finset.univ := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨_, hn, hsp, _⟩ := hP x hx
      have he : (ν x).1 = φ (H.mkQ x) := FrequencyAnnihilator.labels_agree H B hB x
      refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
      · rw [he, ← hzero]
        exact fun hz => hn (φ.injective hz)
      · rw [he]
        exact Finset.mem_map.mpr ⟨H.mkQ x, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩, hsp⟩, rfl⟩
    have hcoeff (p) (hp : p ∈ P.map ν) : s ≤ ‖SpanFiberEnergy.globalCoeff
        (RetainedFiberInputs.ambientSize B (fineSpace H))
        (@RetainedFiberInputs.chart B (fineSpace H) (fun x y => Classical.propDecidable (x = y)) F)
        p.2 p.1‖ := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      rw [← hF]
      exact (hP x hx).1.le.trans_eq (congrArg norm
        (ambient_set_coeff (Dot ι) σ (dotPair_injective ι) T x).symm)
    have hC : q * hi < C := henergy.1
    have hn : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
    refine ((le_div_iff₀ (sub_pos.mpr hC)).2 ?_).trans
      (@RetainedFiberInputs.good_count B (fineSpace H) _ _ _ _
        (fun x y => Classical.propDecidable (x = y)) F R (labels φ Ω a) (P.map ν) hmap
        _ _ _ _ _ hs.le hq
        (by positivity : 0 < QuotientDensityCeiling.density A / 2) hposHi
        (by linarith only [hhiHalf]) hC hhalf hupper
        (fun u hu => by simp [F, retained, hu]) (hcap a ha) hcoeff)
    have hcast : (d : ℝ) * (m : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hct
    have he := henergy.2.trans (mul_le_mul_of_nonneg_right hcast (sq_nonneg s))
    rw [Finset.card_map, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [he]) hn
  have ⟨_, hself, henvelopes⟩ :=
    OriginalNormalizedUpper.normalized_envelopes H B hB A R Ω Q d budget
      hΩ hb hhi hτ hbudget₁ hbudget hρ hlo hhalf hupper hhiHalf hno
  obtain ⟨hw, _⟩ := henvelopes t (Fintype.card I) (by exact_mod_cast Fintype.card_pos) hpt hdiag
  have hdiagMargin : D / (Fintype.card I : ℝ) ≤ 1 / t ^ 20 := by
    apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).2
    simpa only [div_mul_eq_mul_div, one_mul] using hdiag
  exact concrete_gap_on_support (I := I) φ F R Ω Q d ((d + d + finrank K H) * L)
    hΩ hdJ hS hη hq.le hgood hw hself ht hd hp (by positivity) le_rfl hdiagMargin hηq

#print axioms no_shared_data
end SamePoolContradiction
