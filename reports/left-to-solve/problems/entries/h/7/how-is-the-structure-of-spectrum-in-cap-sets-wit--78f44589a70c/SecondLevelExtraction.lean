import SecondLevelBlockTransfer
import PopularPoolRankBound

/-! Extract only from the actual second-level difference pool. Lowering a
threshold to bound the graph labels does not change the retained vertex
membership. The selected offsets also keep their original B witnesses. -/
namespace SecondLevelExtraction

open Finset MixedEnergyGraph
open Classical
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def incidence (B C : Finset G) : ℕ := ∑ q ∈ C, rep B q

def keep (B C : Finset G) (L : ℕ) : Finset G :=
  C.filter (fun q => threshold B L ≤ rep B q)

/-- A large incidence count supplies a large subset of the original
offsets with individually witnessed popularity in B. -/
theorem keep_large (B C : Finset G) {L : ℕ} (hB : B.Nonempty)
    (hI : B.card*C.card ≤ L*incidence B C) :
    C.card ≤ 2*L*(keep B C L).card := by
  let s := threshold B L
  have hupper : incidence B C ≤ (keep B C L).card*B.card+C.card*(s-1) := by
    unfold incidence
    calc
      _ ≤ ∑ q ∈ C, ((if s ≤ rep B q then B.card else 0)+(s-1)) := by
        apply sum_le_sum
        intro q hq
        by_cases h : s ≤ rep B q
        · simp [h]; exact (rep_le B q).trans (Nat.le_add_right _ _)
        · simp [h]; omega
      _ = _ := by
        rw [sum_add_distrib]
        simp only [sum_ite,sum_const,nsmul_eq_mul] <;> rfl
  have hround : 2*L*(s-1) ≤ B.card := by
    have hs : s-1=B.card/(2*L) := by simp [s,threshold]
    rw [hs,Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hh : 2*(B.card*C.card) ≤
      B.card*(2*L*(keep B C L).card)+B.card*C.card := calc
    _ ≤ 2*(L*incidence B C) := Nat.mul_le_mul_left _ hI
    _ ≤ 2*(L*((keep B C L).card*B.card+C.card*(s-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hupper)
    _ = B.card*(2*L*(keep B C L).card)+(2*L*(s-1))*C.card := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hround) _
  have hcancel : B.card*C.card ≤ B.card*(2*L*(keep B C L).card) := by omega
  exact Nat.le_of_mul_le_mul_left hcancel (card_pos.mpr hB)

/-- The original second-level pool is the vertex set. The first-level
pool bound is used only on edge labels of the restricted graph. -/
theorem extract_fixed (B C : Finset G) {L R : ℕ}
    (hB : B.Nonempty) (hC : C.Nonempty) (hL : 0<L)
    (hI : B.card*C.card ≤ L*incidence B C)
    (hpool : (PopularityScale.pool B (2*(2*L)^2)).card*(2*L) ≤ R*C.card) :
    ∃ T ⊆ C, ∃ X ⊆ B, ∃ Z ⊆ B,
      C.card ≤ 16*(2*L)^3*T.card ∧
      (RestrictedGraphPaths.differences T).card ≤
        131072*(2*(2*L)^2)^6*R^4*T.card ∧
      Z ⊆ X.biUnion (fun x => SpectrumPieceExtraction.shift x T) ∧
      B.card ≤ 4*L*Z.card ∧ X.card*T.card ≤ 4*L*B.card ∧
      (∀ q ∈ T, threshold B L ≤ rep B q) := by
  let Q := keep B C L
  let P := 2*L
  let s := threshold B L
  have hp : 0<P := Nat.mul_pos (by decide) hL
  have hkeep : C.card ≤ P*Q.card := keep_large B C hB hI
  have hQ : Q.Nonempty := by
    apply card_pos.mp
    by_contra! hzero
    have hh : Q.card=0 := by omega
    rw [hh,mul_zero] at hkeep
    exact (Nat.not_le_of_gt (card_pos.mpr hC)) hkeep
  have hpop : ∀ q ∈ Q, s ≤ rep B q := fun q hq => (mem_filter.mp hq).2
  have hsize : B.card ≤ P*s := by
    have hdiv := Nat.mod_add_div B.card P
    have hmod := Nat.mod_lt B.card hp
    change B.card ≤ P*(B.card/P+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have henergy := PopularityScale.energy_from_popularity B Q hB hsize hpop
  have hrel : (popular B (threshold B (P^2))).card ≤ R*Q.card := by
    have hb : (popular B (threshold B (P^2))).card*P ≤ (R*Q.card)*P := calc
      _ ≤ R*C.card := hpool
      _ ≤ R*(P*Q.card) := Nat.mul_le_mul_left _ hkeep
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hb hp
  obtain ⟨T,hT,X,hX,Z,hZ,hcount,hdiff,hcover,hmass,hcenters⟩ :=
    PopularOffsetCover.extract_and_cover B Q hB hQ (Nat.pow_pos hp) hp henergy hrel hpop hsize
  have hCcount : C.card ≤ 16*P^3*T.card := calc
    _ ≤ P*Q.card := hkeep
    _ ≤ P*(16*P^2*T.card) := Nat.mul_le_mul_left _ hcount
    _ = _ := by ring
  refine ⟨T,hT.trans (filter_subset _ _),X,hX,Z,hZ,hCcount,hdiff,hcover,?_,?_,?_⟩
  · simpa only [P,← mul_assoc,show 2*2=4 by decide] using hmass
  · simpa only [P,← mul_assoc,show 2*2=4 by decide] using hcenters
  · intro q hq
    exact hpop q (hT hq)

/-- The exact source-selection margin supplies the incidence density needed
by extract_fixed. The loss is charged against selected local energy. -/
theorem incidence_from_source (C B D K : Finset G) (S : G → Finset G)
    {l u M E H t L : ℕ} (hC : C.Nonempty) (hKne : K.Nonempty)
    (hCB : C ⊆ B) (hsub : ∀ a ∈ C, S a ⊆ D)
    (hrel : ∀ a ∈ C, ∀ x ∈ S a, a-x ∈ B)
    (hlarge : ∀ a ∈ C, 2*l < (S a).card)
    (hsize : ∀ a ∈ C, (S a).card ≤ M)
    (hrep : ∀ x ∈ D, rep B x ≤ u)
    (henergy : ∀ a ∈ C, E ≤ energy (S a) K)
    (hloss : 2*(2*l*K.card^2) ≤ E)
    (hMu : 0<M*u) (hK : K.card ≤ H) (ht : 0<t)
    (hmargin : 4*(H^2*(t-1))*(M*u) ≤ C.card*(l+1)*E)
    (hdensity : 4*K.card*(B.card*(SecondLevelBlockTransfer.second D K t).card)*(M*u)
      ≤ L*((l+1)*E)) :
    B.card*(SecondLevelBlockTransfer.second D K t).card ≤
      L*incidence B (SecondLevelBlockTransfer.second D K t) := by
  let T := SecondLevelBlockTransfer.second D K t
  obtain ⟨J,hJ,P,hP,hd,hbound,henergyB,hK2⟩ :=
    SecondLevelBlockTransfer.source_transfer C B D K S hCB hsub hrel hlarge hsize
      hrep henergy hloss hMu hK ht hmargin
  let A := ∑ j ∈ J, energy (P j) K
  let I := incidence B T
  have hcancel := Nat.le_of_mul_le_mul_right (hmargin.trans hbound) hMu
  have hdrop : K.card^2*(t-1) ≤ H^2*(t-1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK 2)
  have hbudget : 2*(K.card^2*(t-1)) ≤ A := by dsimp [A]; omega
  have htrans := SecondLevelBlockTransfer.transfer_incidence J B D K P
    (fun j hj => (hP j hj).1.trans (hsub j (hJ hj))) hd
    (fun j hj x hx => hrel j (hJ hj) x ((hP j hj).1 hx)) t
  change A ≤ J.card*K.card*I+K.card^2*(t-1) at htrans
  have hA : A ≤ 2*(J.card*K.card*I) := by omega
  have hJcard : J.card ≤ C.card := card_le_card hJ
  have hscaled : C.card*((l+1)*E) ≤ C.card*(4*K.card*I*(M*u)) := calc
    _ = C.card*(l+1)*E := by ring
    _ ≤ 2*A*(M*u) := hbound
    _ ≤ 2*(2*(J.card*K.card*I))*(M*u) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
    _ = J.card*(4*K.card*I*(M*u)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hJcard
  have hI := Nat.le_of_mul_le_mul_left hscaled (card_pos.mpr hC)
  have hfinal : (4*K.card*(M*u))*(B.card*T.card) ≤
      (4*K.card*(M*u))*(L*I) := calc
    _ = 4*K.card*(B.card*T.card)*(M*u) := by ring
    _ ≤ L*((l+1)*E) := hdensity
    _ ≤ L*(4*K.card*I*(M*u)) := Nat.mul_le_mul_left _ hI
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hfinal
    (Nat.mul_pos (Nat.mul_pos (by decide) (card_pos.mpr hKne)) hMu)

/-- For the actual K2, all selected offsets still belong to the original
second-level popular differences, not to an enlarged stable pool. -/
theorem extract_actual_second (B D K : Finset G) {t L R : ℕ}
    (ht : 0<t) (hB : B.Nonempty)
    (hC : (SecondLevelBlockTransfer.second D K t).Nonempty) (hL : 0<L)
    (hI : B.card*(SecondLevelBlockTransfer.second D K t).card ≤
      L*incidence B (SecondLevelBlockTransfer.second D K t))
    (hpool : (PopularityScale.pool B (2*(2*L)^2)).card*(2*L) ≤
      R*(SecondLevelBlockTransfer.second D K t).card) :
    ∃ T ⊆ SecondLevelBlockTransfer.second D K t, ∃ X ⊆ B, ∃ Z ⊆ B,
      T ⊆ popular D t ∧
      (SecondLevelBlockTransfer.second D K t).card ≤ 16*(2*L)^3*T.card ∧
      (RestrictedGraphPaths.differences T).card ≤
        131072*(2*(2*L)^2)^6*R^4*T.card ∧
      Z ⊆ X.biUnion (fun x => SpectrumPieceExtraction.shift x T) ∧
      B.card ≤ 4*L*Z.card ∧ X.card*T.card ≤ 4*L*B.card ∧
      (∀ q ∈ T, threshold B L ≤ rep B q) := by
  obtain ⟨T,hT,X,hX,Z,hZ,hcount,hdiff,hcover,hmass,hcenters,hpop⟩ :=
    extract_fixed B (SecondLevelBlockTransfer.second D K t) hB hC hL hI hpool
  exact ⟨T,hT,X,hX,Z,hZ,hT.trans (graph_restricted D K ht),
    hcount,hdiff,hcover,hmass,hcenters,hpop⟩

/-- One handoff from the source selection and numerical margins into an
actual retained subset of K2 with its original block cover. -/
theorem extract_from_source (C B D K : Finset G) (S : G → Finset G)
    {l u M E H t L R : ℕ} (hC : C.Nonempty) (hKne : K.Nonempty)
    (hCB : C ⊆ B) (hsub : ∀ a ∈ C, S a ⊆ D)
    (hrel : ∀ a ∈ C, ∀ x ∈ S a, a-x ∈ B)
    (hlarge : ∀ a ∈ C, 2*l < (S a).card)
    (hsize : ∀ a ∈ C, (S a).card ≤ M)
    (hrep : ∀ x ∈ D, rep B x ≤ u)
    (henergy : ∀ a ∈ C, E ≤ energy (S a) K)
    (hloss : 2*(2*l*K.card^2) ≤ E)
    (hMu : 0<M*u) (hK : K.card ≤ H) (ht : 0<t)
    (hmargin : 4*(H^2*(t-1))*(M*u) ≤ C.card*(l+1)*E)
    (hdensity : 4*K.card*(B.card*(SecondLevelBlockTransfer.second D K t).card)*(M*u)
      ≤ L*((l+1)*E))
    (hC2 : (SecondLevelBlockTransfer.second D K t).Nonempty) (hL : 0<L)
    (hpool : (PopularityScale.pool B (2*(2*L)^2)).card*(2*L) ≤
      R*(SecondLevelBlockTransfer.second D K t).card) :
    ∃ T ⊆ SecondLevelBlockTransfer.second D K t, ∃ X ⊆ B, ∃ Z ⊆ B,
      T ⊆ popular D t ∧
      (SecondLevelBlockTransfer.second D K t).card ≤ 16*(2*L)^3*T.card ∧
      (RestrictedGraphPaths.differences T).card ≤
        131072*(2*(2*L)^2)^6*R^4*T.card ∧
      Z ⊆ X.biUnion (fun x => SpectrumPieceExtraction.shift x T) ∧
      B.card ≤ 4*L*Z.card ∧ X.card*T.card ≤ 4*L*B.card ∧
      (∀ q ∈ T, threshold B L ≤ rep B q) := by
  have hB : B.Nonempty := hC.mono hCB
  have hI := incidence_from_source C B D K S hC hKne hCB hsub hrel hlarge
    hsize hrep henergy hloss hMu hK ht hmargin hdensity
  exact extract_actual_second B D K ht hB hC2 hL hI hpool

section Rank
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Module.Finite F V] [DecidableEq V]

/-- Rank-local sparsity bounds the auxiliary edge pool, while the actual
second-level vertex set C is untouched. The growth and rank budgets are
the explicit hypotheses of the checked initial-pool bound. -/
theorem graph_budget_from_sparsity (Delta B C : Finset V)
    {P R n U cap limit factor Q : ℕ} (hB : B.Nonempty) (hsub : B ⊆ Delta)
    (hP : 2≤P) (hR : 0<R) (hn : 0<n)
    (hgrowth : B.card^2 ≤ R^n*(PopularityScale.pool B P).card)
    (hbudget : ∀ i<n,
      (2*(131072*(2*(PopularityScale.loss P i)^2)^6*R^4)+1)*
        (Nat.log 2 (B.card^2)+1) ≤ U)
    (hlimit : U ≤ limit)
    (hsparse : ∀ W : Submodule F V, Module.finrank F W ≤ limit →
      (Delta.filter (fun x => x ∈ W)).card ≤ cap*Module.finrank F W)
    (hrelative : ∀ i<n, (64*(PopularityScale.loss P i)^4*U*cap)*factor ≤ Q*C.card) :
    (PopularityScale.pool B P).card*factor ≤ Q*C.card := by
  obtain ⟨i,hi,hpool⟩ := PopularPoolRankBound.initial_pool_bound (F := F) Delta B
    hB hsub hP hR hn hgrowth hbudget hlimit hsparse
  exact (Nat.mul_le_mul_right _ hpool).trans (hrelative i hi)

end Rank

#print axioms extract_from_source
#print axioms keep_large
#print axioms incidence_from_source
#print axioms extract_actual_second
#print axioms graph_budget_from_sparsity

end SecondLevelExtraction
