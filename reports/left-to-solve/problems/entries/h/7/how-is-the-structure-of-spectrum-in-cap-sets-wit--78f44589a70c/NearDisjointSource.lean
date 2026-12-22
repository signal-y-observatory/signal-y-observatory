import MixedPoolRecovery

/-! Select near-full, disjoint original source slices, using only the
original representation cap. Charge deleted endpoints before transferring
the mixed-energy estimates to their union. -/
namespace NearDisjointSource

open Finset MixedEnergyGraph SpectrumPieceExtraction

variable {I G : Type*} [DecidableEq I] [AddCommGroup G] [DecidableEq G]

theorem rep_deletion (S R : Finset G) (_hR : R ⊆ S) (q : G) :
    rep S q ≤ rep R q+2*(S\R).card := by
  have hsub : representations S q ⊆
      representations R q ∪ (S\R) ∪ shift q (S\R) := by
    intro b hb
    obtain ⟨hbS,hbq⟩ := mem_filter.mp hb
    by_cases h1 : b ∈ R
    · by_cases h2 : b-q ∈ R
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h1,h2⟩))
      · exact mem_union_right _ (mem_shift.mpr (mem_sdiff.mpr ⟨hbq,h2⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hbS,h1⟩))
  calc
    _ ≤ (representations R q ∪ (S\R) ∪ shift q (S\R)).card := card_le_card hsub
    _ ≤ (representations R q ∪ (S\R)).card+(shift q (S\R)).card := card_union_le _ _
    _ ≤ (representations R q).card+(S\R).card+(shift q (S\R)).card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ = _ := by rw [card_shift]; unfold rep; omega

theorem energy_deletion (S R K : Finset G) (hR : R ⊆ S) {l : ℕ}
    (hl : (S\R).card ≤ l) :
    energy S K ≤ energy R K+2*l*K.card^2 := by
  rw [energy_eq_sum,energy_eq_sum]
  calc
    _ ≤ ∑ p ∈ K ×ˢ K, (rep R (diff p)+2*l) := sum_le_sum fun p _ =>
      (rep_deletion S R hR (diff p)).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hl) _)
    _ = _ := by rw [sum_add_distrib]; simp [pow_two]; ring

section Selection
variable {X : Type*} [DecidableEq X]

/-- A feasible selection retains each original slice up to l deletions.
The retained slices themselves, not their coordinate readings, are
pairwise disjoint. -/
def feasible (S : I → Finset X) (l : ℕ) (J : Finset I) : Prop :=
  ∃ P : I → Finset X,
    (∀ j ∈ J, P j ⊆ S j ∧ (S j\P j).card ≤ l) ∧
    (J : Set I).PairwiseDisjoint P

theorem maximal_selection (C : Finset I) (D : Finset X) (S : I → Finset X)
    {l : ℕ} (hsub : ∀ i ∈ C, S i ⊆ D) (hlarge : ∀ i ∈ C, 2*l < (S i).card) :
    ∃ J ⊆ C, ∃ P : I → Finset X,
      (∀ j ∈ J, P j ⊆ S j ∧ (S j\P j).card ≤ l) ∧
      (J : Set I).PairwiseDisjoint P ∧
      J.biUnion P ⊆ D ∧
      (∀ i ∈ C, l < (S i ∩ J.biUnion P).card) := by
  classical
  let F := C.powerset.filter (feasible S l)
  have hF : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨by simp,?_⟩⟩
    exact ⟨fun _ => ∅,by simp,by simp⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image F (fun J => J.card) hF
  obtain ⟨hJC,hfeas⟩ := mem_filter.mp hJ
  have hJC' := mem_powerset.mp hJC
  obtain ⟨P,hP,hd⟩ := hfeas
  let U := J.biUnion P
  have hU : U ⊆ D := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    exact hsub j (hJC' hj) ((hP j hj).1 hxj)
  refine ⟨J,hJC',P,hP,hd,hU,?_⟩
  intro i hi
  change l < (S i ∩ U).card
  by_cases hsel : i ∈ J
  · have hp := hP i hsel
    have hcard := card_sdiff_of_subset hp.1
    have hbig := hlarge i hi
    have hsmall := hp.2
    have hcount : (P i).card ≤ (S i ∩ U).card := card_le_card fun x hx =>
      mem_inter.mpr ⟨hp.1 hx,mem_biUnion.mpr ⟨i,hsel,hx⟩⟩
    omega
  · by_contra! hsmall
    let Q (j : I) := if j=i then S i\U else P j
    have hnew : feasible S l (insert i J) := by
      refine ⟨Q,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · have he : S j\(S j\U) = S j ∩ U := by
            ext x
            simp only [mem_sdiff,mem_inter]
            tauto
          simp only [Q,if_pos rfl,he]
          exact ⟨sdiff_subset,hsmall⟩
        · have hne : j ≠ i := fun he => hsel (he ▸ hj)
          simpa [Q,hne] using hP j hj
      · intro j hj k hk hjk
        change Disjoint (Q j) (Q k)
        have hj' : j ∈ insert i J := hj
        have hk' : k ∈ insert i J := hk
        by_cases hjEq : j=i
        · subst j
          have hkJ : k ∈ J := (mem_insert.mp hk').resolve_left (Ne.symm hjk)
          simp only [Q,if_pos rfl,if_neg (Ne.symm hjk)]
          rw [disjoint_left]
          intro x hx hxk
          exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨k,hkJ,hxk⟩)
        · have hjJ : j ∈ J := (mem_insert.mp hj').resolve_left hjEq
          by_cases hkEq : k=i
          · subst k
            simp only [Q,if_neg hjEq,if_pos rfl]
            rw [disjoint_left]
            intro x hxj hx
            exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,hjJ,hxj⟩)
          · have hkJ : k ∈ J := (mem_insert.mp hk').resolve_left hkEq
            simpa [Q,hjEq,hkEq] using hd hjJ hkJ hjk
    have hnewF : insert i J ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hJC'),hnew⟩
    have hle := hmax _ hnewF
    rw [card_insert_of_notMem hsel] at hle
    omega

/-- Count the intersections with the selected union using the original
multiplicity bound at each covered point. -/
theorem incidence_budget (C : Finset I) (U : Finset X) (S : I → Finset X)
    {l u : ℕ} (hlarge : ∀ i ∈ C, l < (S i ∩ U).card)
    (hcap : ∀ x ∈ U, (C.filter fun i => x ∈ S i).card ≤ u) :
    C.card*(l+1) ≤ U.card*u := by
  have he : (∑ i ∈ C, (S i ∩ U).card) =
      ∑ x ∈ U, (C.filter fun i => x ∈ S i).card := by
    have hf (i : I) : S i ∩ U = U.filter (fun x => x ∈ S i) := by
      ext x
      simp [and_comm]
    simp only [hf,card_filter]
    exact sum_comm
  calc
    _ = ∑ _i ∈ C, (l+1) := by simp
    _ ≤ ∑ i ∈ C, (S i ∩ U).card := sum_le_sum fun i hi => hlarge i hi
    _ = _ := he
    _ ≤ ∑ _x ∈ U, u := sum_le_sum hcap
    _ = _ := by simp

end Selection

/-- For original difference slices, membership directly supplies the
representation witness in the block. -/
theorem reflected_incidence_cap (C B D : Finset G) (S : G → Finset G)
    {u : ℕ} (hCB : C ⊆ B) (hrel : ∀ a ∈ C, ∀ x ∈ S a, a-x ∈ B)
    (hrep : ∀ x ∈ D, rep B x ≤ u) :
    ∀ x ∈ D, (C.filter fun a => x ∈ S a).card ≤ u := by
  intro x hx
  refine (card_le_card (show C.filter (fun a => x ∈ S a) ⊆ representations B x from ?_)).trans
    (hrep x hx)
  intro a ha
  obtain ⟨haC,hax⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hCB haC,hrel a haC x hax⟩

/-- Aggregate the exact deletion charge across disjoint original pieces. -/
theorem retained_energy (J : Finset I) (D K : Finset G)
    (S P : I → Finset G) {l : ℕ}
    (hS : ∀ j ∈ J, S j ⊆ D)
    (hP : ∀ j ∈ J, P j ⊆ S j ∧ (S j\P j).card ≤ l)
    (hd : (J : Set I).PairwiseDisjoint P) :
    (∑ j ∈ J, energy (S j) K) ≤ energy D K+J.card*(2*l*K.card^2) := calc
  _ ≤ ∑ j ∈ J, (energy (P j) K+2*l*K.card^2) :=
    sum_le_sum fun j hj => energy_deletion (S j) (P j) K (hP j hj).1 (hP j hj).2
  _ = (∑ j ∈ J, energy (P j) K)+J.card*(2*l*K.card^2) := by simp [sum_add_distrib]
  _ ≤ _ := Nat.add_le_add_right
    (MixedPoolRecovery.disjoint_energy J D K P (fun j hj => (hP j hj).1.trans (hS j hj)) hd) _

/-- One checked selection, two simultaneous budgets: the covered mass
and the energy of the same original source slices. -/
theorem reflected_selection (C B D K : Finset G) (S : G → Finset G)
    {l u M E : ℕ} (hCB : C ⊆ B)
    (hsub : ∀ a ∈ C, S a ⊆ D)
    (hrel : ∀ a ∈ C, ∀ x ∈ S a, a-x ∈ B)
    (hlarge : ∀ a ∈ C, 2*l < (S a).card)
    (hsize : ∀ a ∈ C, (S a).card ≤ M)
    (hrep : ∀ x ∈ D, rep B x ≤ u)
    (henergy : ∀ a ∈ C, E ≤ energy (S a) K)
    (hloss : 2*(2*l*K.card^2) ≤ E) :
    ∃ J ⊆ C, ∃ P : G → Finset G,
      (∀ j ∈ J, P j ⊆ S j ∧ (S j\P j).card ≤ l) ∧
      (J : Set G).PairwiseDisjoint P ∧ J.biUnion P ⊆ D ∧
      C.card*(l+1) ≤ (J.biUnion P).card*u ∧
      C.card*(l+1) ≤ J.card*M*u ∧
      J.card*E ≤ 2*energy D K := by
  obtain ⟨J,hJ,P,hP,hd,hU,hlargeU⟩ := maximal_selection C D S hsub hlarge
  have hmass := incidence_budget C (J.biUnion P) S hlargeU
    (fun x hx => reflected_incidence_cap C B D S hCB hrel hrep x (hU hx))
  have hupper : (J.biUnion P).card ≤ J.card*M :=
    card_biUnion_le_card_mul _ _ _ fun i hi =>
      (card_le_card (hP i hi).1).trans (hsize i (hJ hi))
  have hlow : J.card*E ≤ ∑ j ∈ J, energy (S j) K := by
    simpa using sum_le_sum (s := J) (fun j hj => henergy j (hJ hj))
  have hagg := retained_energy J D K S P (fun j hj => hsub j (hJ hj)) hP hd
  have hcharge : 2*(J.card*(2*l*K.card^2)) ≤ J.card*E := by
    calc
      _ = J.card*(2*(2*l*K.card^2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hloss
  exact ⟨J,hJ,P,hP,hd,hU,hmass,hmass.trans (Nat.mul_le_mul_right _ hupper),by omega⟩

/-- The selected family supplies an explicit threshold for second-level
popularity, using the previous first-pool size envelope L. -/
theorem reflected_second_level (C B D K : Finset G) (S : G → Finset G)
    {l u M E L t : ℕ} (hCB : C ⊆ B)
    (hsub : ∀ a ∈ C, S a ⊆ D)
    (hrel : ∀ a ∈ C, ∀ x ∈ S a, a-x ∈ B)
    (hlarge : ∀ a ∈ C, 2*l < (S a).card)
    (hsize : ∀ a ∈ C, (S a).card ≤ M)
    (hrep : ∀ x ∈ D, rep B x ≤ u)
    (henergy : ∀ a ∈ C, E ≤ energy (S a) K)
    (hloss : 2*(2*l*K.card^2) ≤ E)
    (hMu : 0 < M*u) (hK : K.card ≤ L) (ht : 0<t)
    (hmargin : 4*(L^2*(t-1))*(M*u) ≤ C.card*(l+1)*E) :
    C.card*(l+1)*E ≤ 2*energy D K*(M*u) ∧
    energy D K ≤ 2*(∑ p ∈ good D K t, rep D (diff p)) ∧
    (good D K t).image diff ⊆ popular D t := by
  obtain ⟨J,hJ,P,hP,hd,hU,hmass,hcount,hE⟩ :=
    reflected_selection C B D K S hCB hsub hrel hlarge hsize hrep henergy hloss
  have hbound : C.card*(l+1)*E ≤ 2*energy D K*(M*u) := calc
    _ ≤ (J.card*M*u)*E := Nat.mul_le_mul_right _ hcount
    _ = (J.card*E)*(M*u) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hE
  have hcancel := Nat.le_of_mul_le_mul_right (hmargin.trans hbound) hMu
  have hbudget : 2*(L^2*(t-1)) ≤ energy D K := by omega
  exact ⟨hbound,MixedPoolRecovery.second_level_mass D K ht hK hbudget⟩

#print axioms reflected_second_level
#print axioms maximal_selection
#print axioms energy_deletion
#print axioms reflected_selection

end NearDisjointSource
