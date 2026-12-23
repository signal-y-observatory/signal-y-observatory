import SpectrumPopularAnchors

/-! Bateman–Katz §6: two displacements at one original anchor.
Recover both endpoints, then separate diagonal and distinct offsets. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumFourierMoment SpectrumDifferenceFibers SpectrumPopularAnchors

namespace SpectrumCommonAnchors
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def anchors (P : Finset G) (d : G) : Finset ↥P :=
  univ.filter fun a => (a:G)-d ∈ P
def offsets (P : Finset G) (j : ℕ) (a : ↥P) : Finset G :=
  (band P j).filter fun d => a ∈ anchors P d
def common (P : Finset G) (d e : G) : Finset ↥P := anchors P d ∩ anchors P e

theorem anchor_card (P : Finset G) (d : G) :
    (anchors P d).card = SpectrumDifferenceFibers.multiplicity P d := by
  unfold SpectrumDifferenceFibers.multiplicity
  symm
  apply card_bij (fun p _ => p.1)
  · intro p hp
    have h := (mem_filter.mp hp).2
    change (p.1:G)-(p.2:G)=d at h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [← h,sub_sub_cancel]
    exact p.2.property
  · intro p hp q hq he
    apply Prod.ext he
    apply Subtype.ext
    have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    change (p.1:G)-(p.2:G)=(q.1:G)-(q.2:G) at h
    rw [he] at h
    exact sub_right_inj.mp h
  · intro a ha
    let b : ↥P := ⟨(a:G)-d,(mem_filter.mp ha).2⟩
    refine ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    change (a:G)-((a:G)-d)=d
    exact sub_sub_cancel _ _

theorem row_offsets_card (P : Finset G) (j : ℕ) (a : ↥P) :
    (offsets P j a).card = (neighbors P j a).card := by
  symm
  apply card_bij (fun (b : ↥P) _ => (a:G)-(b:G))
  · intro b hb
    refine mem_filter.mpr ⟨(mem_filter.mp hb).2,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [sub_sub_cancel]
    exact b.property
  · intro b _ c _ he
    exact Subtype.ext (sub_right_inj.mp he)
  · intro d hd
    obtain ⟨hd,ha⟩ := mem_filter.mp hd
    let b : ↥P := ⟨(a:G)-d,(mem_filter.mp ha).2⟩
    have he : (a:G)-(b:G)=d := sub_sub_cancel _ _
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩,he⟩

theorem common_indicator (P : Finset G) (d e : G) :
    (common P d e).card =
      ∑ a : ↥P, if a∈anchors P d ∧ a∈anchors P e then 1 else 0 := by
  rw [card_eq_sum_ones,← sum_filter]
  congr 1
  ext a
  simp [common]

theorem offset_indicator (P : Finset G) (j : ℕ) (a : ↥P) :
    (offsets P j a).card =
      ∑ d ∈ band P j, if a∈anchors P d then 1 else 0 := by
  rw [card_eq_sum_ones,← sum_filter]
  rfl

def overlap (P : Finset G) (j : ℕ) : ℕ :=
  ∑ d ∈ band P j, ∑ e ∈ band P j, (common P d e).card
def offDiagonal (P : Finset G) (j : ℕ) : ℕ :=
  ∑ d ∈ band P j, ∑ e ∈ (band P j).erase d, (common P d e).card

theorem overlap_exact (P : Finset G) (j : ℕ) :
    overlap P j = ∑ a : ↥P, (neighbors P j a).card^2 := by
  unfold overlap
  simp_rw [common_indicator]
  calc
    _ = ∑ d ∈ band P j, ∑ a : ↥P, ∑ e ∈ band P j,
      (if a∈anchors P d ∧ a∈anchors P e then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro d _
        exact sum_comm
    _ = ∑ a : ↥P, ∑ d ∈ band P j, ∑ e ∈ band P j,
      (if a∈anchors P d ∧ a∈anchors P e then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [← row_offsets_card, offset_indicator, pow_two, sum_mul_sum]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      by_cases hd : a∈anchors P d <;> by_cases he : a∈anchors P e <;>
        simp [hd,he]

theorem diagonal_exact (P : Finset G) (j : ℕ) :
    ∑ d ∈ band P j, (common P d d).card = (graphPairs P j).card := by
  rw [graph_card]
  apply sum_congr rfl
  intro d _
  simpa [common] using anchor_card P d

theorem overlap_split (P : Finset G) (j : ℕ) :
    offDiagonal P j + (graphPairs P j).card = overlap P j := by
  rw [← diagonal_exact]
  unfold offDiagonal overlap
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  exact sum_erase_add _ _ hd

theorem offDiagonal_lower (P : Finset G) (j : ℕ) :
    (graphPairs P j).card^2 ≤
      P.card*(offDiagonal P j + (graphPairs P j).card) := by
  rw [overlap_split,overlap_exact,graph_degree_sum]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset ↥P) 1
    (fun a => (neighbors P j a).card)

/-- Exact original endpoints a-e and a-d. -/
def recover (P : Finset G) (d e : G) (a : ↥(common P d e)) : AddressPair P :=
  (⟨(a.1:G)-e,(mem_filter.mp (mem_inter.mp a.property).2).2⟩,
   ⟨(a.1:G)-d,(mem_filter.mp (mem_inter.mp a.property).1).2⟩)

theorem recover_displacement (P : Finset G) (d e : G) (a : ↥(common P d e)) :
    displacement P (recover P d e a) = d-e := by
  change ((a.1:G)-e)-((a.1:G)-d)=d-e
  abel

theorem recover_injective (P : Finset G) (d e : G) :
    Function.Injective (recover P d e) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  have he := congrArg (fun p : AddressPair P => (p.1:G)) h
  change (a.1:G)-e=(b.1:G)-e at he
  exact sub_left_inj.mp he

theorem shared_le_multiplicity (P : Finset G) (d e : G) :
    (common P d e).card ≤ SpectrumDifferenceFibers.multiplicity P (d-e) := by
  unfold SpectrumDifferenceFibers.multiplicity
  rw [← Fintype.card_coe (common P d e),← Fintype.card_coe (fiber P (d-e))]
  apply Fintype.card_le_of_injective
    (fun a : ↥(common P d e) => (⟨recover P d e a,
      mem_filter.mpr ⟨mem_univ _,recover_displacement P d e a⟩⟩ : ↥(fiber P (d-e))))
  intro a b h
  exact recover_injective P d e (congrArg Subtype.val h)

theorem distinct_recovery (P : Finset G) (d e : G) (h : d≠e) (a : ↥(common P d e)) :
    displacement P (recover P d e a) ≠ 0 ∧
      (recover P d e a).1 ≠ (recover P d e a).2 := by
  have hn : displacement P (recover P d e a) ≠ 0 := by
    rw [recover_displacement]
    exact sub_ne_zero.mpr h
  refine ⟨hn,?_⟩
  intro he
  apply hn
  change ((recover P d e a).1:G)-((recover P d e a).2:G)=0
  rw [he,sub_self]

#print axioms anchor_card
#print axioms row_offsets_card
#print axioms overlap_exact
#print axioms overlap_split
#print axioms offDiagonal_lower
#print axioms recover_displacement
#print axioms recover_injective
#print axioms shared_le_multiplicity
#print axioms distinct_recovery
end SpectrumCommonAnchors
