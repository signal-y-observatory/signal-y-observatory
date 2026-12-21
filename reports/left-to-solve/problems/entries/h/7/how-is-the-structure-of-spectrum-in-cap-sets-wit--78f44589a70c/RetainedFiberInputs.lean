import FiberEnergyCount
import FourierRemoval

/-! Normalize the spectrum of each retained indicator fiber. Empty fibers contribute
zero to the raw average and are not divided by their total mass. -/

open scoped BigOperators Classical
noncomputable section

namespace RetainedFiberInputs

variable {U V : Type*} [AddCommGroup U] [Fintype U] [AddCommGroup V] [Fintype V]
  [DecidableEq V]

def density (A : Finset V) : ℝ := (A.card : ℝ) / (Fintype.card V : ℝ)

def spectrumMass (A : Finset V) (L : Finset (AddChar V ℂ)) : ℝ :=
  ∑ ψ ∈ L, ‖FourierRemoval.fourier A ψ‖ ^ 2

def total (A : Finset V) : ℝ :=
  spectrumMass A (Finset.univ.erase 0)

theorem total_eq (A : Finset V) : total A = density A * (1 - density A) := by
  have hzero : ‖FourierRemoval.fourier A (0 : AddChar V ℂ)‖ = density A := by
    simp [FourierRemoval.fourier, density, nsmul_eq_mul]
  have h := Finset.sum_erase_add (Finset.univ : Finset (AddChar V ℂ))
    (fun ψ => ‖FourierRemoval.fourier A ψ‖ ^ 2) (Finset.mem_univ 0)
  have hparse := FourierRemoval.set_parseval A
  change total A + ‖FourierRemoval.fourier A (0 : AddChar V ℂ)‖ ^ 2 =
    ∑ ψ, ‖FourierRemoval.fourier A ψ‖ ^ 2 at h
  rw [hparse, hzero] at h
  calc
    total A = density A - density A ^ 2 := eq_sub_of_add_eq h
    _ = _ := by ring

theorem total_bounds (A : Finset V) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : hi < 1) (h₁ : lo ≤ density A) (h₂ : density A ≤ hi) :
    0 < lo * (1 - hi) ∧ lo * (1 - hi) ≤ total A ∧ total A ≤ hi := by
  rw [total_eq]
  refine ⟨mul_pos hlo (sub_pos.mpr hhi), ?_, ?_⟩
  · exact mul_le_mul h₁ (sub_le_sub_left h₂ 1) (sub_nonneg.mpr hhi.le) (hlo.le.trans h₁)
  · nlinarith only [h₂, sq_nonneg (density A)]

def normalized (A : Finset V) (L : Finset (AddChar V ℂ)) : ℝ :=
  spectrumMass A (L.erase 0) / total A

theorem normalized_cap (A : Finset V) (L : Finset (AddChar V ℂ)) {lo hi cap : ℝ}
    (hlo : 0 < lo) (hhi : hi < 1) (h₁ : lo ≤ density A) (h₂ : density A ≤ hi)
    (hcap₀ : 0 ≤ cap) (hcap : spectrumMass A (L.erase 0) ≤ cap) :
    normalized A L ≤ cap / (lo * (1 - hi)) := by
  obtain ⟨hp, hlow, _⟩ := total_bounds A hlo hhi h₁ h₂
  exact (div_le_div_of_nonneg_right hcap (hp.le.trans hlow)).trans
    (div_le_div_of_nonneg_left hcap₀ hp hlow)

def chart (A : U → Finset V) (x : U × V) : ℝ := if x.2 ∈ A x.1 then 1 else 0

def ambientSize (U V : Type*) [Fintype U] [Fintype V] : ℝ :=
  (Fintype.card U : ℝ) * (Fintype.card V : ℝ)

theorem chart_local (A : U → Finset V) (u : U) (ψ : AddChar V ℂ) :
    SpanFiberEnergy.localCoeff (ambientSize U V) (chart A) u ψ =
      FourierRemoval.fourier (A u) ψ := by
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : ambientSize U V / (Fintype.card U : ℝ) = (Fintype.card V : ℝ) := by
    unfold ambientSize
    field_simp
  unfold SpanFiberEnergy.localCoeff FourierRemoval.fourier
  rw [hd, Complex.ofReal_natCast]
  congr 1
  calc
    _ = ∑ v : V, if v ∈ A u then ψ v else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ A u <;> simp [chart, hv]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem chart_energy (A : U → Finset V) (u : U) (L : Finset (AddChar V ℂ)) :
    SpanFiberEnergy.localEnergy (ambientSize U V) (chart A) L u =
      spectrumMass (A u) L := by
  simp only [SpanFiberEnergy.localEnergy, spectrumMass, chart_local]

def good (A : U → Finset V) (R : Finset U) (L : Finset (AddChar V ℂ)) (q : ℝ) : Finset U :=
  R.filter fun u => q ≤ normalized (A u) L

/-- Global surviving coefficients give the raw average; a positive threshold excludes empty
fibers. The upper density bound converts that threshold to a normalized one. -/
theorem good_count (A : U → Finset V) (R : Finset U) (L : Finset (AddChar V ℂ))
    (P : Finset (AddChar V ℂ × AddChar U ℂ)) (hP : P ⊆ L.erase 0 ×ˢ Finset.univ)
    {s q lo hi C : ℝ} (hs : 0 ≤ s) (hq : 0 < q)
    (hlo : 0 < lo) (hhi₀ : 0 < hi) (hhi : hi < 1) (ht : q * hi < C)
    (h₁ : ∀ u ∈ R, lo ≤ density (A u)) (h₂ : ∀ u, density (A u) ≤ hi)
    (hbad : ∀ u ∉ R, A u = ∅)
    (hC : ∀ u, spectrumMass (A u) (L.erase 0) ≤ C)
    (hlarge : ∀ p ∈ P, s ≤ ‖SpanFiberEnergy.globalCoeff
      (ambientSize U V) (chart A) p.2 p.1‖) :
    (Fintype.card U : ℝ) * ((P.card : ℝ) * s ^ 2 - q * hi) / (C - q * hi) ≤
      ((good A R L q).card : ℝ) := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hD : ambientSize U V ≠ 0 := (mul_pos hU hV).ne'
  let e (u : U) := spectrumMass (A u) (L.erase 0)
  have ha : (P.card : ℝ) * s ^ 2 ≤ (∑ u, e u) / (Fintype.card U : ℝ) := by
    simpa only [chart_energy] using
      SpanFiberEnergy.average_lower_bound (ambientSize U V) hD (chart A) L P hP hs hlarge
  have hct := FiberEnergyCount.reaching_count e (q * hi) ((P.card : ℝ) * s ^ 2) C ht hC ha
  have hsubset : FiberEnergyCount.reaching e (q * hi) ⊆ good A R L q := by
    intro u hu
    have hraw : q * hi ≤ e u := (Finset.mem_filter.mp hu).2
    have hR : u ∈ R := by
      by_contra h
      have he : e u = 0 := by simp [e, hbad u h, spectrumMass, FourierRemoval.fourier]
      have ht₀ : 0 < q * hi := mul_pos hq hhi₀
      linarith
    obtain ⟨hp, hl, hh⟩ := total_bounds (A u) hlo hhi (h₁ u hR) (h₂ u)
    refine Finset.mem_filter.mpr ⟨hR, ?_⟩
    apply (le_div_iff₀ (hp.trans_le hl)).2
    exact (mul_le_mul_of_nonneg_left hh hq.le).trans hraw
  exact hct.trans (by exact_mod_cast Finset.card_le_card hsubset)

end RetainedFiberInputs

#print axioms RetainedFiberInputs.total_eq
#print axioms RetainedFiberInputs.normalized_cap
#print axioms RetainedFiberInputs.chart_energy
#print axioms RetainedFiberInputs.good_count
