import SpanFiberEnergy

/-! From a lower bound on average energy to a count of fibers above threshold. -/

open scoped BigOperators

noncomputable section

namespace FiberEnergyCount

variable {ι : Type*} [Fintype ι]

def reaching (e : ι → ℝ) (threshold : ℝ) : Finset ι :=
  Finset.univ.filter fun i => threshold ≤ e i

theorem capped_sum (e : ι → ℝ) (threshold cap : ℝ) (hc : ∀ i, e i ≤ cap) :
    (∑ i, e i) ≤ (Fintype.card ι : ℝ) * threshold +
      ((reaching e threshold).card : ℝ) * (cap - threshold) := by
  calc
    _ ≤ ∑ i, (threshold + if threshold ≤ e i then cap - threshold else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · linarith [hc i]
      · rename_i h
        have hi : e i ≤ threshold := le_of_not_ge h
        linarith
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [reaching, nsmul_eq_mul, mul_sub]

/-- If the mean is at least `lower`, a cap `cap` forces many entries to reach `threshold`. -/
theorem reaching_count [Nonempty ι] (e : ι → ℝ) (threshold lower cap : ℝ)
    (ht : threshold < cap) (hc : ∀ i, e i ≤ cap)
    (hl : lower ≤ (∑ i, e i) / (Fintype.card ι : ℝ)) :
    (Fintype.card ι : ℝ) * (lower - threshold) / (cap - threshold) ≤
      ((reaching e threshold).card : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs := (le_div_iff₀ hN).mp hl
  have hu := capped_sum e threshold cap hc
  apply (div_le_iff₀ (sub_pos.mpr ht)).2
  linarith only [hs, hu, mul_comm lower (Fintype.card ι : ℝ),
    mul_sub (Fintype.card ι : ℝ) lower threshold]

variable {U V : Type*} [AddCommGroup U] [Fintype U] [AddCommGroup V] [Fintype V]

theorem spectrum_reaching_count (D : ℝ) (hD : D ≠ 0) (f : U × V → ℝ)
    (L : Finset (AddChar V ℂ)) (P : Finset (AddChar V ℂ × AddChar U ℂ))
    (hP : P ⊆ L.erase 0 ×ˢ Finset.univ) {s : ℝ} (hs : 0 ≤ s)
    (hlarge : ∀ p ∈ P, s ≤ ‖SpanFiberEnergy.globalCoeff D f p.2 p.1‖)
    (threshold cap : ℝ) (ht : threshold < cap)
    (hc : ∀ u, SpanFiberEnergy.localEnergy D f (L.erase 0) u ≤ cap) :
    (Fintype.card U : ℝ) * ((P.card : ℝ) * s ^ 2 - threshold) / (cap - threshold) ≤
      ((reaching (SpanFiberEnergy.localEnergy D f (L.erase 0)) threshold).card : ℝ) :=
  reaching_count _ threshold _ cap ht hc
    (SpanFiberEnergy.average_lower_bound D hD f L P hP hs hlarge)

end FiberEnergyCount

#print axioms FiberEnergyCount.capped_sum
#print axioms FiberEnergyCount.reaching_count
#print axioms FiberEnergyCount.spectrum_reaching_count
