import SpectrumPopularityTrim
import TernarySpectrumSampling

/-! Close Proposition 6.1 from the actual original cap-set inputs.
A fourth-energy upper bound follows from the eighth moment, and the
90% filter leaves all large subsets above the original half threshold. -/

noncomputable section
open scoped Classical
open Finset SpectrumFourierMoment SpectrumPopularityTrim
open TernarySpectrumQuotient QuotientDensityCeiling RobustSpectrumEnergy
open TernarySpectrumSampling

namespace RobustNonSmoothingSource

/-- A deliberately coarse positive constant avoids any hidden root
or asymptotic choice. It depends only on the eighth moment constant. -/
def fourthConstant (C : ℝ) : ℝ := max 1 (256*C)

theorem fourthConstant_pos (C : ℝ) : 0<fourthConstant C :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem fourthConstant_cube (C : ℝ) : 256*C≤fourthConstant C^3 := by
  have h1 : (1:ℝ)≤fourthConstant C := le_max_left _ _
  have hC : 256*C≤fourthConstant C := le_max_right _ _
  have hB : 0≤fourthConstant C := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hB
  have h3 := mul_le_mul_of_nonneg_right h2 hB
  nlinarith only [hC,h2,h3]

section Scales
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem fourth_upper (D : Finset G) {n ε C : ℝ} (hn : 0<n) (_hC : 0≤C)
    (hM : (D.card:ℝ)≤16*n^(3+3*ε))
    (hE : ((collisions D 4).card:ℝ)≤C*n^(15+30*ε)) :
    ((collisions D 2).card:ℝ)≤fourthConstant C*n^(7+12*ε) := by
  have hM2 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤D.card) hM 2
  have hE0 : 0≤((collisions D 4).card:ℝ) := by positivity
  have hM0 : 0≤(16*n^(3+3*ε))^2 := sq_nonneg _
  have hprod := mul_le_mul hM2 hE hE0 hM0
  have he : (16*n^(3+3*ε))^2*(C*n^(15+30*ε))=256*C*n^(21+36*ε) := by
    rw [mul_pow,← Real.rpow_natCast (n^(3+3*ε)) 2,← Real.rpow_mul hn.le]
    calc
      _ = 256*C*(n^((3+3*ε)*(2:ℕ))*n^(15+30*ε)) := by ring
      _ = _ := by rw [← Real.rpow_add hn]; congr 2; push_cast; ring
  have hu : (fourthConstant C*n^(7+12*ε))^3=(fourthConstant C)^3*n^(21+36*ε) := by
    rw [mul_pow,← Real.rpow_natCast (n^(7+12*ε)) 3,← Real.rpow_mul hn.le]
    congr 2
    push_cast
    ring
  have h := (fourth_eighth D).trans hprod
  rw [he] at h
  have hfin := h.trans (mul_le_mul_of_nonneg_right (fourthConstant_cube C) (Real.rpow_nonneg hn.le _))
  rw [← hu] at hfin
  exact le_of_pow_le_pow_left₀ (by decide : 3≠0) (by positivity [fourthConstant_pos C]) hfin

def popularityThreshold (C n ε : ℝ) : ℝ := 40*fourthConstant C*n^(4+12*ε)

theorem popularity_pos {C n ε : ℝ} (hn : 0<n) :
    0<popularityThreshold C n ε := by
  unfold popularityThreshold
  positivity [fourthConstant_pos C]

theorem popularity_budget {M C n ε : ℝ} (hn : 0<n) (hM : n^3/4≤M) :
    10*(fourthConstant C*n^(7+12*ε))≤popularityThreshold C n ε*M := by
  have hT := popularity_pos (C := C) (ε := ε) hn
  calc
    _ = popularityThreshold C n ε*(n^3/4) := by
      unfold popularityThreshold
      rw [← Real.rpow_natCast n 3]
      calc
        _ = 10*fourthConstant C*n^(4+12*ε+(3:ℕ)) := by rw [show 4+12*ε+(3:ℕ)=7+12*ε by push_cast; ring]; ring
        _ = _ := by rw [Real.rpow_add hn]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM hT.le

end Scales

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "V" => (ι → K)

set_option maxHeartbeats 500000 in
/-- The original cap, density and affine no-increment hypotheses
produce the retained robust subset directly. -/
theorem source_robust {ε : ℝ} {k : ℕ} (hε : 0≤ε) (hε1 : ε<1)
    (hgap : 3+6*ε≤3*ε*(k:ℝ))
    (hN : sourceThreshold ε k≤(Fintype.card ι:ℝ))
    (A : Finset V) (hρ : 0<density A)
    (hrecip : (density A)⁻¹≤(Fintype.card ι:ℝ)^(1+ε))
    (hcap : ∀ a b c : ↥A, (a:V)+(b:V)+(c:V)=0 →
      ¬(a≠b ∧ a≠c ∧ b≠c))
    (hinc : NoIncrement A (Fintype.card ι)) :
    let n : ℝ := Fintype.card ι
    let C := sourceConstant k
    let D := vectorSpectrum A
    let P := kept D (popularityThreshold C n ε)
    P⊆D ∧ symmetric P ∧ 9*D.card≤10*P.card ∧
      (9/40:ℝ)*n^3≤(P.card:ℝ) ∧ (P.card:ℝ)≤16*n^(3+3*ε) ∧
      (∀ x∈P,(degree P x:ℝ)≤popularityThreshold C n ε) ∧
      ((collisions P 4).card:ℝ)≤C*n^(15+30*ε) ∧
      ∀ Q : Finset V, Q⊆P → 3*P.card≤5*Q.card →
        (D.card:ℝ)^4/(4096*n^(5+5*ε))≤((collisions Q 2).card:ℝ) := by
  dsimp only
  let n : ℝ := Fintype.card ι
  let C : ℝ := sourceConstant k
  let D := vectorSpectrum A
  let T := popularityThreshold C n ε
  let P := kept D T
  have hn9r : (9:ℝ)≤n := (le_max_left _ _).trans hN
  have hn9 : 9≤Fintype.card ι := by
    change (9:ℝ)≤(Fintype.card ι:ℝ) at hn9r
    exact_mod_cast hn9r
  have hn : 0<n := by linarith
  have hC : 0≤C := by unfold C sourceConstant; exact (by norm_num : (0:ℝ)≤16).trans (le_max_left _ _)
  obtain ⟨hlo,hhi,_⟩ := source_bounds A (Fintype.card ι) (Nat.le_trans (by decide : 2≤9) hn9)
    hρ hrecip hcap (diagonal_margin hn9 A hε1.le hρ hrecip) hinc
  have h8 : ((collisions D 4).card:ℝ)≤C*n^(15+30*ε) :=
    source_non_smoothing hε hε1 hgap hN A hρ hrecip hcap hinc
  have h4 := fourth_upper D hn hC hhi h8
  have ht : 0<T := popularity_pos hn
  obtain ⟨hsub,hsym,hkeep,hdegree,hmono,_⟩ :=
    trim_source A hρ ht h4 (popularity_budget (C := C) (ε := ε) hn hlo)
  change P⊆D ∧ symmetric P ∧ 9*D.card≤10*P.card ∧
      (9/40:ℝ)*n^3≤(P.card:ℝ) ∧ (P.card:ℝ)≤16*n^(3+3*ε) ∧
      (∀ x∈P,(degree P x:ℝ)≤T) ∧
      ((collisions P 4).card:ℝ)≤C*n^(15+30*ε) ∧
      ∀ Q : Finset V, Q⊆P → 3*P.card≤5*Q.card →
        (D.card:ℝ)^4/(4096*n^(5+5*ε))≤((collisions Q 2).card:ℝ)
  refine ⟨hsub,hsym,hkeep,?_,?_,hdegree,?_,?_⟩
  · have hkeep' : 9*(D.card:ℝ)≤10*(P.card:ℝ) := by exact_mod_cast hkeep
    change n^3/4≤(D.card:ℝ) at hlo
    linarith only [hkeep',hlo]
  · exact (show (P.card:ℝ)≤(D.card:ℝ) by exact_mod_cast card_le_card hsub).trans hhi
  · exact (show ((collisions P 4).card:ℝ)≤((collisions D 4).card:ℝ) by exact_mod_cast hmono).trans h8
  · intro Q hQ hmajor
    exact source_quadruple_lower A Q hn hρ hrecip (hQ.trans hsub) (major_kept_is_half D Q T hkeep hmajor)

#print axioms fourth_upper
#print axioms popularity_budget
#print axioms source_robust
end RobustNonSmoothingSource
