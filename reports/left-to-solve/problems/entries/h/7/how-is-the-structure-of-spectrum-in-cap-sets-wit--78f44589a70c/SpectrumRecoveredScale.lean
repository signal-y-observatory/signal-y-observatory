import SpectrumOverlapBand

/-! Bateman–Katz §6: recovered difference scale. All offsets stay
in the same original spectrum. The fourth moment controls the tail,
and the eighth-moment image bound transfers a sufficient cutoff budget.
Strict height descent is conditional on the cutoff being below the
original height, not on a claimed bound for the source constants. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumOverlapBand SpectrumCommonAnchors
namespace SpectrumRecoveredScale

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev m (P : Finset G) (d : G) := SpectrumDifferenceFibers.multiplicity P d
abbrev E4 (P : Finset G) := (SpectrumFourierMoment.collisions P 2).card
abbrev E8 (P : Finset G) := (SpectrumFourierMoment.collisions P 4).card

def recovered (P : Finset G) (j k : ℕ) : Finset G :=
  (overlapBand P j k).image PopularDifferenceEnergy.diff

def upperTail (P : Finset G) (j k U : ℕ) : Finset G :=
  (recovered P j k).filter fun d => U ≤ m P d

def retained (P : Finset G) (j k U : ℕ) : Finset G :=
  (recovered P j k).filter fun d => m P d < U

def refined (P : Finset G) (j k U l : ℕ) : Finset G :=
  (retained P j k U).filter fun d => Nat.log 2 (m P d) = l

/-- Every selected difference is charged against the original fourth
moment, with no distinctness or representative assumption on addresses. -/
theorem fourth_budget (P T : Finset G) (u : ℕ)
    (hu : ∀ d∈T, u ≤ m P d) : u^2*T.card ≤ E4 P := by
  change u^2*T.card ≤ (SpectrumFourierMoment.collisions P 2).card
  rw [energy_by_displacement]
  calc
    _ = ∑ _d ∈ T, u^2 := by simp [mul_comm]
    _ ≤ ∑ d ∈ T, m P d^2 := by
      apply sum_le_sum
      intro d hd
      simpa only [pow_two] using Nat.mul_le_mul (hu d hd) (hu d hd)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem recovered_fourth (P : Finset G) (j k : ℕ) :
    (2^k)^2*(recovered P j k).card ≤ E4 P := by
  apply fourth_budget
  intro d hd
  exact (recovered_nonzero P j k d hd).2

theorem tail_budget (P : Finset G) (j k U : ℕ) :
    U^2*(upperTail P j k U).card ≤ E4 P :=
  fourth_budget P _ U fun _d hd => (mem_filter.mp hd).2

theorem retained_half (P : Finset G) (j k U : ℕ) (hU : 0<U)
    (hbudget : 2*E4 P ≤ U^2*(recovered P j k).card) :
    (recovered P j k).card ≤ 2*(retained P j k U).card := by
  have htail : 2*(upperTail P j k U).card ≤ (recovered P j k).card := by
    refine Nat.le_of_mul_le_mul_left (c := U^2) ?_ (Nat.pow_pos hU)
    calc
      U^2*(2*(upperTail P j k U).card) =
          2*(U^2*(upperTail P j k U).card) := by ring
      _ ≤ 2*E4 P := Nat.mul_le_mul_left _ (tail_budget P j k U)
      _ ≤ _ := hbudget
  have hsplit : recovered P j k = retained P j k U ∪ upperTail P j k U := by
    ext d
    simp only [retained,upperTail,mem_union,mem_filter]
    constructor
    · intro hd
      by_cases h : m P d < U
      · exact Or.inl ⟨hd,h⟩
      · exact Or.inr ⟨hd,by omega⟩
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  have hcard : (recovered P j k).card ≤
      (retained P j k U).card+(upperTail P j k U).card := by
    rw [hsplit]
    exact card_union_le _ _
  omega

/-- Transfer the cutoff test from the known eighth-moment bound:
E8 positive is necessary to cancel it. -/
theorem image_cutoff (P : Finset G) (j k U : ℕ) (hE : 0<E8 P)
    (h : 2*E4 P*E8 P ≤ U^2*((2^j)^4*(overlapBand P j k).card^2)) :
    2*E4 P ≤ U^2*(recovered P j k).card := by
  apply Nat.le_of_mul_le_mul_right _ hE
  calc
    2*E4 P*E8 P ≤ U^2*((2^j)^4*(overlapBand P j k).card^2) := h
    _ ≤ U^2*((recovered P j k).card*E8 P) :=
      Nat.mul_le_mul_left _ (recovered_image_bound P j k)
    _ = _ := by ring

theorem refined_bounds (P : Finset G) (j k U l : ℕ) (d : G)
    (hd : d∈refined P j k U l) :
    d∈recovered P j k ∧ d≠0 ∧ 2^k≤m P d ∧ m P d<U ∧
      2^l≤m P d ∧ m P d<2^(l+1) := by
  obtain ⟨hret,hlog⟩ := mem_filter.mp hd
  obtain ⟨hD,hU⟩ := mem_filter.mp hret
  have h := recovered_nonzero P j k d hD
  have hp : m P d ≠ 0 := by
    have hpos : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    exact Nat.ne_of_gt (lt_of_lt_of_le hpos h.2)
  have hb := (Nat.log_eq_iff (Or.inr ⟨(by decide : 1<2),hp⟩)).1 hlog
  exact ⟨hD,h.1,h.2,hU,hb.1,hb.2⟩

/-- A second dyadic partition, of the retained recovered difference
pool only. Each offset still has its original membership witness. -/
theorem refined_total (P : Finset G) (j k U : ℕ) :
    (retained P j k U).card =
      ∑ l ∈ range (bucketCount P), (refined P j k U l).card := by
  exact card_eq_sum_card_fiberwise (s := retained P j k U)
    (t := range (bucketCount P)) (f := fun d => Nat.log 2 (m P d))
    (fun d _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (multiplicity_le_card P d))))

theorem refined_selection (P : Finset G) (j k U : ℕ) (hU : 0<U)
    (hbudget : 2*E4 P ≤ U^2*(recovered P j k).card) :
    ∃ l∈range (bucketCount P),
      (recovered P j k).card ≤ 2*bucketCount P*(refined P j k U l).card ∧
      ∀ d∈refined P j k U l, d∈recovered P j k ∧ d≠0 ∧
        2^k≤m P d ∧ m P d<U ∧ 2^l≤m P d ∧ m P d<2^(l+1) := by
  obtain ⟨l,hl,hmax⟩ := exists_max_image (range (bucketCount P))
    (fun l => (refined P j k U l).card)
    ⟨0,mem_range.mpr (by unfold bucketCount; omega)⟩
  have hcard : (retained P j k U).card ≤ bucketCount P*(refined P j k U l).card := by
    rw [refined_total P j k U]
    calc
      _ ≤ ∑ _i ∈ range (bucketCount P), (refined P j k U l).card := sum_le_sum hmax
      _ = _ := by simp
  refine ⟨l,hl,?_,refined_bounds P j k U l⟩
  calc
    _ ≤ 2*(retained P j k U).card := retained_half P j k U hU hbudget
    _ ≤ 2*(bucketCount P*(refined P j k U l).card) := Nat.mul_le_mul_left _ hcard
    _ = _ := by ring

/-- When the sufficient cutoff lies at or below the initial dyadic
height, the nonempty recovered class moves strictly downward. -/
theorem descending_scale (P : Finset G) (j k U : ℕ) (hU : 0<U)
    (hD : (recovered P j k).Nonempty) (hbelow : U≤2^j)
    (hbudget : 2*E4 P ≤ U^2*(recovered P j k).card) :
    ∃ l<j, (refined P j k U l).Nonempty ∧
      (recovered P j k).card ≤ 2*bucketCount P*(refined P j k U l).card := by
  obtain ⟨l,hl,hcard,hbounds⟩ := refined_selection P j k U hU hbudget
  have hn : (refined P j k U l).Nonempty := by
    apply card_pos.mp
    by_contra! hzero
    have hz : (refined P j k U l).card=0 := by omega
    rw [hz,mul_zero] at hcard
    exact (Nat.not_le_of_lt (card_pos.mpr hD)) hcard
  obtain ⟨d,hd⟩ := hn
  have h := hbounds d hd
  have hlt : 2^l < 2^j := lt_of_lt_of_le (lt_of_le_of_lt h.2.2.2.2.1 h.2.2.2.1) hbelow
  have hj : l<j := by
    by_contra! hle
    have hge : 2^j ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) hle
    omega
  exact ⟨l,hj,⟨d,hd⟩,hcard⟩

theorem descent_from_image (P : Finset G) (j k U : ℕ) (hU : 0<U)
    (hD : (recovered P j k).Nonempty) (hbelow : U≤2^j) (hE : 0<E8 P)
    (h : 2*E4 P*E8 P ≤ U^2*((2^j)^4*(overlapBand P j k).card^2)) :
    ∃ l<j, (refined P j k U l).Nonempty ∧
      (recovered P j k).card ≤ 2*bucketCount P*(refined P j k U l).card :=
  descending_scale P j k U hU hD hbelow (image_cutoff P j k U hE h)


/-- A nonempty recovered overlap band either yields strict height
descent, or fails the exact original-height moment budget. The latter
is a named open gate on this same class, not a convergence assertion. -/
theorem descent_or_small_class (P : Finset G) (j k : ℕ)
    (hS : (overlapBand P j k).Nonempty) :
    (∃ l<j, (refined P j k (2^j) l).Nonempty ∧
      (recovered P j k).card ≤ 2*bucketCount P*(refined P j k (2^j) l).card) ∨
      (2^j)^6*(overlapBand P j k).card^2 < 2*E4 P*E8 P := by
  have hr : 0 < (2:ℕ)^j := Nat.pow_pos (by decide)
  have hD : (recovered P j k).Nonempty := by
    obtain ⟨p,hp⟩ := hS
    exact ⟨PopularDifferenceEnergy.diff p,mem_image.mpr ⟨p,hp,rfl⟩⟩
  have hbound : (2^j)^4*(overlapBand P j k).card^2 ≤
      (recovered P j k).card*E8 P := recovered_image_bound P j k
  have hp : 0 < (2^j)^4*(overlapBand P j k).card^2 :=
    Nat.mul_pos (Nat.pow_pos hr) (Nat.pow_pos (card_pos.mpr hS))
  have hE : 0<E8 P := by
    by_contra! hn
    have hz : E8 P = 0 := by omega
    rw [hz,mul_zero] at hbound
    omega
  by_cases h : 2*E4 P*E8 P ≤ (2^j)^6*(overlapBand P j k).card^2
  · left
    apply descent_from_image P j k (2^j) hr hD le_rfl hE
    calc
      _ ≤ (2^j)^6*(overlapBand P j k).card^2 := h
      _ = _ := by ring
  · exact Or.inr (lt_of_not_ge h)


/-- The new class is a subset of the original spectrum's next band.
The full next band has at least its cardinality and energy. -/
theorem refined_subset_band (P : Finset G) (j k U l : ℕ) :
    refined P j k U l ⊆ band P l := by
  intro d hd
  have h := refined_bounds P j k U l d hd
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,h.2.2.2.2⟩
  have hp : 0 < (2:ℕ)^l := Nat.pow_pos (by decide)
  exact lt_of_lt_of_le hp h.2.2.2.2.1

theorem next_band_energy (P : Finset G) (j k U l : ℕ) :
    (2^l)^2*(refined P j k U l).card ≤ bandEnergy P l := by
  unfold bandEnergy
  calc
    _ = ∑ _d ∈ refined P j k U l, (2^l)^2 := by simp [mul_comm]
    _ ≤ ∑ d ∈ refined P j k U l, m P d^2 := by
      apply sum_le_sum
      intro d hd
      have h := (refined_bounds P j k U l d hd).2.2.2.2.1
      simpa only [pow_two] using Nat.mul_le_mul h h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (refined_subset_band P j k U l)
      (fun _ _ _ => Nat.zero_le _)


/-- Independent two-address budget. Together with the image lower bound,
this prevents a low-overlap class from sustaining too many offset pairs. -/
theorem recovered_pair_budget (P : Finset G) (j k : ℕ) :
    2^k*(recovered P j k).card ≤ P.card^2 := by
  rw [← multiplicity_sum P]
  calc
    _ = ∑ _d ∈ recovered P j k, 2^k := by simp [mul_comm]
    _ ≤ ∑ d ∈ recovered P j k, m P d :=
      sum_le_sum fun d hd => (recovered_nonzero P j k d hd).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem overlap_pair_ceiling (P : Finset G) (j k : ℕ) :
    (2^j)^4*(overlapBand P j k).card^2*2^k ≤ P.card^2*E8 P := by
  calc
    _ ≤ ((recovered P j k).card*E8 P)*2^k :=
      Nat.mul_le_mul_right _ (recovered_image_bound P j k)
    _ = (2^k*(recovered P j k).card)*E8 P := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (recovered_pair_budget P j k)


/-- Eliminate the selected class size using its mass. This is the
division-free version of the lower overlap-height bound in §6. -/
theorem overlap_mass_pair_ceiling (P : Finset G) (j k : ℕ)
    (hm : offDiagonal P j ≤ bucketCount P*2^(k+1)*(overlapBand P j k).card) :
    (2^j)^4*(offDiagonal P j)^2 ≤
      4*(bucketCount P)^2*2^k*P.card^2*E8 P := by
  have hs : (offDiagonal P j)^2 ≤
      (bucketCount P*2^(k+1)*(overlapBand P j k).card)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hm hm
  calc
    _ ≤ (2^j)^4*(bucketCount P*2^(k+1)*(overlapBand P j k).card)^2 :=
      Nat.mul_le_mul_left _ hs
    _ = (4*(bucketCount P)^2*2^k)*
        ((2^j)^4*(overlapBand P j k).card^2*2^k) := by rw [pow_succ]; ring
    _ ≤ (4*(bucketCount P)^2*2^k)*(P.card^2*E8 P) :=
      Nat.mul_le_mul_left _ (overlap_pair_ceiling P j k)
    _ = _ := by ring

/-- A sufficient test for descent stated using overlap mass rather than
an independently assumed size of the selected offset class. -/
theorem descent_from_mass (P : Finset G) (j k : ℕ)
    (hm : offDiagonal P j ≤ bucketCount P*2^(k+1)*(overlapBand P j k).card)
    (hpos : 0<offDiagonal P j)
    (hcut : 2*E4 P*E8 P*(bucketCount P*2^(k+1))^2 ≤
      (2^j)^6*(offDiagonal P j)^2) :
    ∃ l<j, (refined P j k (2^j) l).Nonempty ∧
      (recovered P j k).card ≤ 2*bucketCount P*(refined P j k (2^j) l).card := by
  have hS : (overlapBand P j k).Nonempty := by
    apply card_pos.mp
    by_contra! hn
    have hz : (overlapBand P j k).card=0 := by omega
    rw [hz,mul_zero] at hm
    omega
  have hp : 0 < (bucketCount P*2^(k+1))^2 :=
    Nat.pow_pos (Nat.mul_pos (by unfold bucketCount; omega) (Nat.pow_pos (by decide)))
  have hs : (offDiagonal P j)^2 ≤
      (bucketCount P*2^(k+1)*(overlapBand P j k).card)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hm hm
  have h : 2*E4 P*E8 P ≤ (2^j)^6*(overlapBand P j k).card^2 := by
    refine Nat.le_of_mul_le_mul_right (c := (bucketCount P*2^(k+1))^2) ?_ hp
    calc
      _ ≤ (2^j)^6*(offDiagonal P j)^2 := hcut
      _ ≤ (2^j)^6*(bucketCount P*2^(k+1)*(overlapBand P j k).card)^2 :=
        Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  rcases descent_or_small_class P j k hS with hd|hn
  · exact hd
  · exact False.elim (Nat.not_lt_of_ge h hn)

#print axioms overlap_mass_pair_ceiling
#print axioms descent_from_mass
#print axioms recovered_pair_budget
#print axioms overlap_pair_ceiling
#print axioms refined_subset_band
#print axioms next_band_energy
#print axioms descent_or_small_class
#print axioms fourth_budget
#print axioms recovered_fourth
#print axioms retained_half
#print axioms image_cutoff
#print axioms refined_bounds
#print axioms refined_total
#print axioms refined_selection
#print axioms descending_scale
#print axioms descent_from_image
end SpectrumRecoveredScale
