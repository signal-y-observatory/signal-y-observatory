import FrequencyAnnihilator
import ConcreteFourierGap
import QuotientDrawWitnesses

/-! A sampled frequency span in the quotient by H cuts each spatial H-fiber
into genuine affine slices. Their ambient codimension charges both H and
the sampled span, and the selected characters descend to the local quotient. -/

open Module FrequencyAnnihilator QuotientFrequencyChart
open TwoListSpanSampling TwoDrawFamilyBridge FourierOverlapPayoff
open scoped Classical
noncomputable section

namespace SampledSpanQuotient

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K

abbrev liftSpan (H : Submodule K X) (W : Submodule K (X ⧸ H)) : Submodule K X :=
  W.comap H.mkQ

abbrev sliceDir (H : Submodule K X) (W : Submodule K (X ⧸ H)) : Submodule K X :=
  fineSpace (liftSpan H W)

abbrev localDir (H : Submodule K X) (W : Submodule K (X ⧸ H)) :
    Submodule K (fineSpace H) :=
  (sliceDir H W).comap (fineSpace H).subtype

theorem lift_rank (H : Submodule K X) (W : Submodule K (X ⧸ H)) :
    finrank K (liftSpan H W) = finrank K H + finrank K W := by
  let D := liftSpan H W
  let f : D →ₗ[K] (X ⧸ H) := H.mkQ.comp D.subtype
  have hHD : H ≤ D := by
    intro x hx
    change H.mkQ x ∈ W
    have hx' : x ∈ LinearMap.ker H.mkQ := by simpa only [Submodule.ker_mkQ] using hx
    rw [LinearMap.mem_ker.mp hx']
    exact W.zero_mem
  have hk : finrank K (LinearMap.ker f) = finrank K H := by
    dsimp [f]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact (Submodule.comapSubtypeEquivOfLe hHD).finrank_eq
  have hr : LinearMap.range f = W := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hy
      obtain ⟨x, hx⟩ := H.mkQ_surjective y
      have hxD : x ∈ D := by
        change H.mkQ x ∈ W
        rwa [hx]
      exact ⟨⟨x, hxD⟩, hx⟩
  have hdim := f.finrank_range_add_finrank_ker
  have hrd : finrank K (LinearMap.range f) = finrank K W :=
    congrArg (fun S : Submodule K (X ⧸ H) => finrank K S) hr
  change finrank K D = _
  omega

theorem slice_in_fiber (H : Submodule K X) (W : Submodule K (X ⧸ H)) :
    sliceDir H W ≤ fineSpace H := by
  apply LinearMap.BilinForm.orthogonal_le
  intro x hx
  change H.mkQ x ∈ W
  have hx' : x ∈ LinearMap.ker H.mkQ := by simpa only [Submodule.ker_mkQ] using hx
  rw [LinearMap.mem_ker.mp hx']
  exact W.zero_mem

theorem ambient_codim (H : Submodule K X) (W : Submodule K (X ⧸ H)) :
    finrank K (X ⧸ sliceDir H W) = finrank K H + finrank K W := by
  have hsum := (sliceDir H W).finrank_quotient_add_finrank
  have hn := LinearMap.BilinForm.finrank_orthogonal
    (dot_nondegenerate (ι := ι)) (liftSpan H W)
  change finrank K (sliceDir H W) = finrank K X - finrank K (liftSpan H W) at hn
  have hle := Submodule.finrank_le (liftSpan H W)
  rw [← lift_rank H W]
  omega

theorem supported_codim (H : Submodule K X) (pool a : Finset (X ⧸ H)) (d : ℕ)
    (ha : 0 < sampleLaw pool d (start : State K (X ⧸ H)) a) :
    finrank K (X ⧸ sliceDir H (lineSpan a)) ≤ finrank K H + d := by
  obtain ⟨_, hc⟩ := QuotientDrawWitnesses.support pool a d ha
  rw [ambient_codim, ← hc]
  exact Nat.add_le_add_left (finrank_span_finset_le_card (R := K) a) _

def restrictChar (H : Submodule K X) (W : Submodule K (X ⧸ H)) :
    AddChar (fineSpace H ⧸ (localDir H W).toAddSubgroup) ℂ ↪ AddChar (fineSpace H) ℂ where
  toFun ψ := ψ.compAddMonoidHom (QuotientAddGroup.mk' (localDir H W).toAddSubgroup)
  inj' := AddChar.compAddMonoidHom_injective_left _ QuotientAddGroup.mk_surjective

theorem chosen_label_descends (H C : Submodule K X) (hC : IsCompl C (fineSpace H))
    (W : Submodule K (X ⧸ H)) {y : X ⧸ H} (hy : y ∈ W) (hn : y ≠ 0) :
    ∃ ψ ≠ 0, restrictChar H W ψ = label H C hC y := by
  obtain ⟨x, rfl⟩ := H.mkQ_surjective y
  have hker : localDir H W ≤ LinearMap.ker (fine (Dot ι) (splitting H C hC) x) := by
    intro v hv
    have hv' : (v : X) ∈ sliceDir H W := hv
    have hzero : Dot ι x (v : X) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hv') x hy
    have he : splitting H C hC (0, v) = (v : X) := by
      change (↑(0 : C) : X) + ↑v = ↑v
      simp
    rw [LinearMap.mem_ker, fine_apply, he]
    exact hzero
  let ψ : AddChar (fineSpace H ⧸ (localDir H W).toAddSubgroup) ℂ :=
    (charOf ((localDir H W).liftQ (fine (Dot ι) (splitting H C hC) x) hker) :
      AddChar (fineSpace H ⧸ localDir H W) ℂ)
  have he : restrictChar H W ψ = label H C hC (H.mkQ x) := by
    rw [label_mk]
    ext v
    rfl
  refine ⟨ψ, fun hz => hn ?_, he⟩
  have hz' : label H C hC (H.mkQ x) = 0 := by
    rw [← he, hz]
    ext v
    simp [restrictChar]
  have hx := (zero_iff H C hC x).1 hz'
  exact LinearMap.mem_ker.mp (by simpa only [Submodule.ker_mkQ] using hx)

theorem selected_labels_fit (H C : Submodule K X) (hC : IsCompl C (fineSpace H))
    (Ω a : Finset (X ⧸ H)) :
    (ConcreteFourierGap.labels (label H C hC) Ω a).erase 0 ⊆
      (Finset.univ.erase 0).map (restrictChar H (lineSpan a)) := by
  intro z hz
  obtain ⟨hn, hz'⟩ := Finset.mem_erase.mp hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz'
  have hspan : y ∈ lineSpan a := (Finset.mem_filter.mp hy).2
  have hy0 : y ≠ 0 := by
    intro he
    subst y
    apply hn
    simpa only [map_zero] using (zero_iff H C hC (0 : X)).2 H.zero_mem
  obtain ⟨ψ, hψ, he⟩ := chosen_label_descends H C hC (lineSpan a) hspan hy0
  exact Finset.mem_map.mpr ⟨ψ, Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ _⟩, he⟩

theorem same_affine_slice (H C : Submodule K X) (hC : IsCompl C (fineSpace H))
    (W : Submodule K (X ⧸ H)) (u : C) (v w : fineSpace H) :
    QuotientAddGroup.mk' (localDir H W).toAddSubgroup v =
      QuotientAddGroup.mk' (localDir H W).toAddSubgroup w ↔
    splitting H C hC (u,v) - splitting H C hC (u,w) ∈ sliceDir H W := by
  change ((v : fineSpace H ⧸ (localDir H W).toAddSubgroup) = (w : fineSpace H ⧸ (localDir H W).toAddSubgroup)) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
  change (↑(v - w) : X) ∈ sliceDir H W ↔ splitting H C hC (u - u, v - w) ∈ sliceDir H W
  rw [sub_self]
  have he : splitting H C hC (0, v - w) = (↑(v - w) : X) := by
    change (↑(0 : C) : X) + ↑(v - w) = ↑(v - w)
    simp
  rw [he]

#print axioms ambient_codim
#print axioms supported_codim
#print axioms chosen_label_descends
#print axioms same_affine_slice
#print axioms selected_labels_fit
end SampledSpanQuotient
