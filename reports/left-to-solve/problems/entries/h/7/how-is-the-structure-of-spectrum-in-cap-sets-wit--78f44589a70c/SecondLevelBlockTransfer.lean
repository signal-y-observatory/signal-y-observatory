import NearDisjointSource

/-! The second-level pool is selected using representations in D. Transfer
only the actual retained local energy through the original reflected slices,
then collapse the multiplicity of the first-level pairs. -/
namespace SecondLevelBlockTransfer

open Finset MixedEnergyGraph

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def second (D K : Finset G) (t : ℕ) : Finset G :=
  (good D K t).image diff

theorem local_rep_sum_le (J : Finset G) (D : Finset G) (P : G → Finset G)
    (hsub : ∀ j ∈ J, P j ⊆ D) (hd : (J : Set G).PairwiseDisjoint P) (q : G) :
    (∑ j ∈ J, rep (P j) q) ≤ rep D q := by
  have hdis : (J : Set G).PairwiseDisjoint (fun j => representations (P j) q) := by
    intro i hi j hj hij
    change Disjoint (representations (P i) q) (representations (P j) q)
    rw [disjoint_left]
    intro x hx hy
    exact (disjoint_left.mp (hd hi hj hij)) (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have hcover : J.biUnion (fun j => representations (P j) q) ⊆ representations D q := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hx,hxq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hsub j hj hx,hsub j hj hxq⟩
  unfold rep
  rw [← card_biUnion hdis]
  exact card_le_card hcover

theorem local_energy_split (J : Finset G) (D K : Finset G) (P : G → Finset G)
    (hsub : ∀ j ∈ J, P j ⊆ D) (hd : (J : Set G).PairwiseDisjoint P) (t : ℕ) :
    (∑ j ∈ J, energy (P j) K) ≤
      (∑ p ∈ good D K t, ∑ j ∈ J, rep (P j) (diff p)) + K.card^2*(t-1) := by
  let A := K ×ˢ K
  let w (p : G × G) := ∑ j ∈ J, rep (P j) (diff p)
  have hA : A.card = K.card^2 := by simp [A,pow_two]
  have he : (∑ j ∈ J, energy (P j) K) = ∑ p ∈ A, w p := by
    simp only [energy_eq_sum,A,w]
    exact sum_comm
  rw [he]
  calc
    _ ≤ ∑ p ∈ A, ((if t ≤ rep D (diff p) then w p else 0)+(t-1)) := by
      apply sum_le_sum
      intro p hp
      by_cases hh : t ≤ rep D (diff p)
      · simp [hh]
      · have hb := local_rep_sum_le J D P hsub hd (diff p)
        change w p ≤ rep D (diff p) at hb
        simp [hh]
        omega
    _ = _ := by
      rw [sum_add_distrib]
      simp only [sum_ite,sum_const,nsmul_eq_mul]
      change (∑ p ∈ good D K t, w p) + A.card*(t-1) = _
      rw [hA]

/-- Fixing a first endpoint and the difference recovers the other
endpoint, so each second-level reading has at most |K| first-level
representations, even if the pool is restricted. -/
theorem fiber_multiplicity (D K : Finset G) (t : ℕ) (q : G) :
    ((good D K t).filter (fun p => diff p = q)).card ≤ K.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  · intro p hp r hr he
    rcases p with ⟨a,b⟩
    rcases r with ⟨c,d⟩
    change a=c at he
    subst c
    have h1 := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp hr).2
    change a-b=q at h1
    change a-d=q at h2
    have h := congrArg (fun x : G => a-x) (h1.trans h2.symm)
    have hb : b=d := by simpa using h
    subst d
    rfl

theorem weighted_collapse (B D K : Finset G) (t : ℕ) :
    (∑ p ∈ good D K t, rep B (diff p)) ≤
      K.card*(∑ q ∈ second D K t, rep B q) := by
  let A := good D K t
  let T := second D K t
  let F (q : G) := A.filter (fun p => diff p=q)
  have hd : (T : Set G).PairwiseDisjoint F := by
    intro q hq r hr hqr
    change Disjoint (F q) (F r)
    rw [disjoint_left]
    intro p hp1 hp2
    exact hqr ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  have he : T.biUnion F = A := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,hp⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hp).1
    · intro hp
      exact mem_biUnion.mpr ⟨diff p,mem_image.mpr ⟨p,hp,rfl⟩,mem_filter.mpr ⟨hp,rfl⟩⟩
  calc
    _ = ∑ p ∈ T.biUnion F, rep B (diff p) := by rw [he]
    _ = ∑ q ∈ T, ∑ p ∈ F q, rep B (diff p) := sum_biUnion hd
    _ = ∑ q ∈ T, (F q).card*rep B q := by
      apply sum_congr rfl
      intro q hq
      calc
        _ = ∑ _p ∈ F q, rep B q := sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
        _ = _ := by simp
    _ ≤ ∑ q ∈ T, K.card*rep B q := sum_le_sum fun q _ =>
      Nat.mul_le_mul_right _ (fiber_multiplicity D K t q)
    _ = _ := by rw [mul_sum]

/-- The discarded mass is charged once over the disjoint selected slices.
Their surviving labels transfer to B by reflection, not by equating
unwitnessed projected points. -/
theorem transfer_incidence (J B D K : Finset G) (P : G → Finset G)
    (hsub : ∀ j ∈ J, P j ⊆ D) (hd : (J : Set G).PairwiseDisjoint P)
    (hrel : ∀ j ∈ J, ∀ x ∈ P j, j-x ∈ B) (t : ℕ) :
    (∑ j ∈ J, energy (P j) K) ≤
      J.card*K.card*(∑ q ∈ second D K t, rep B q)+K.card^2*(t-1) := by
  have hlocal := local_energy_split J D K P hsub hd t
  have hsum : (∑ p ∈ good D K t, ∑ j ∈ J, rep (P j) (diff p)) ≤
      J.card*K.card*(∑ q ∈ second D K t, rep B q) := calc
    _ ≤ ∑ p ∈ good D K t, J.card*rep B (diff p) := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ _j ∈ J, rep B (diff p) := sum_le_sum fun j hj =>
          MixedPoolRecovery.reflected_rep_bound (P j) B j (diff p) (hrel j hj)
        _ = _ := by simp
    _ = J.card*(∑ p ∈ good D K t, rep B (diff p)) := by rw [mul_sum]
    _ ≤ J.card*(K.card*(∑ q ∈ second D K t, rep B q)) :=
      Nat.mul_le_mul_left _ (weighted_collapse B D K t)
    _ = _ := by ring
  exact hlocal.trans (Nat.add_le_add_right hsum _)

theorem incidence_energy (B T : Finset G) :
    (∑ q ∈ T, rep B q)^2 ≤ B.card*energy B T := by
  have he : (∑ q ∈ T, rep B q) = ∑ x ∈ B, (PopularityScale.offsetsAt B T x).card := by
    change (∑ q ∈ T, (PopularOffsetCover.targets B B q).card) = _
    simp only [PopularOffsetCover.target_center_count,PopularityScale.offsetsAt,card_filter]
    exact sum_comm
  rw [he]
  have hcs : (∑ x ∈ B, (PopularityScale.offsetsAt B T x).card)^2 ≤
      B.card*(∑ x ∈ B, (PopularityScale.offsetsAt B T x).card^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) B (fun _ => 1)
      (fun x => (PopularityScale.offsetsAt B T x).card)
  exact hcs.trans (Nat.mul_le_mul_left _ (PopularityScale.pair_count B T))

theorem transfer_energy (J B D K : Finset G) (P : G → Finset G) {t : ℕ}
    (hsub : ∀ j ∈ J, P j ⊆ D) (hd : (J : Set G).PairwiseDisjoint P)
    (hrel : ∀ j ∈ J, ∀ x ∈ P j, j-x ∈ B) (ht : 0<t)
    (hbudget : 2*(K.card^2*(t-1)) ≤ ∑ j ∈ J, energy (P j) K) :
    (∑ j ∈ J, energy (P j) K)^2 ≤
      (2*J.card*K.card)^2*(B.card*energy B (second D K t)) ∧
    second D K t ⊆ popular D t := by
  have h := transfer_incidence J B D K P hsub hd hrel t
  have hkeep : (∑ j ∈ J, energy (P j) K) ≤
      (2*J.card*K.card)*(∑ q ∈ second D K t, rep B q) := by
    have he : (2*J.card*K.card)*(∑ q ∈ second D K t, rep B q) =
        2*(J.card*K.card*(∑ q ∈ second D K t, rep B q)) := by ring
    rw [he]
    omega
  refine ⟨?_,graph_restricted D K ht⟩
  calc
    _ ≤ ((2*J.card*K.card)*(∑ q ∈ second D K t, rep B q))^2 :=
      Nat.pow_le_pow_left hkeep 2
    _ = (2*J.card*K.card)^2*(∑ q ∈ second D K t, rep B q)^2 := by rw [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (incidence_energy B (second D K t))

/-- Local energy survives selection itself, not just aggregation in D. -/
theorem selected_local_energy (J : Finset G) (K : Finset G) (S P : G → Finset G)
    {l E : ℕ} (hP : ∀ j ∈ J, P j ⊆ S j ∧ (S j\P j).card ≤ l)
    (henergy : ∀ j ∈ J, E ≤ energy (S j) K)
    (hloss : 2*(2*l*K.card^2) ≤ E) :
    J.card*E ≤ 2*(∑ j ∈ J, energy (P j) K) := by
  have hkeep (j : G) (hj : j ∈ J) : E ≤ 2*energy (P j) K := by
    have h := (henergy j hj).trans (NearDisjointSource.energy_deletion
      (S j) (P j) K (hP j hj).1 (hP j hj).2)
    omega
  calc
    _ = ∑ _j ∈ J, E := by simp
    _ ≤ ∑ j ∈ J, 2*energy (P j) K := sum_le_sum hkeep
    _ = _ := by rw [mul_sum]

/-- The same selection and source-scale margin now produce mixed energy
back in B against an actual subset of the popular differences of D. -/
theorem source_transfer (C B D K : Finset G) (S : G → Finset G)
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
    ∃ J ⊆ C, ∃ P : G → Finset G,
      (∀ j ∈ J, P j ⊆ S j ∧ (S j\P j).card ≤ l) ∧
      (J : Set G).PairwiseDisjoint P ∧
      C.card*(l+1)*E ≤ 2*(∑ j ∈ J, energy (P j) K)*(M*u) ∧
      (∑ j ∈ J, energy (P j) K)^2 ≤
        (2*J.card*K.card)^2*(B.card*energy B (second D K t)) ∧
      second D K t ⊆ popular D t := by
  obtain ⟨J,hJ,P,hP,hd,hU,hmass,hcount,hE⟩ :=
    NearDisjointSource.reflected_selection C B D K S hCB hsub hrel hlarge
      hsize hrep henergy hloss
  have hlocal := selected_local_energy J K S P hP (fun j hj => henergy j (hJ hj)) hloss
  have hbound : C.card*(l+1)*E ≤ 2*(∑ j ∈ J, energy (P j) K)*(M*u) := calc
    _ ≤ (J.card*M*u)*E := Nat.mul_le_mul_right _ hcount
    _ = (J.card*E)*(M*u) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hlocal
  have hcancel := Nat.le_of_mul_le_mul_right (hmargin.trans hbound) hMu
  have hdrop : K.card^2*(t-1) ≤ L^2*(t-1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK 2)
  have hbudget : 2*(K.card^2*(t-1)) ≤ ∑ j ∈ J, energy (P j) K := by omega
  exact ⟨J,hJ,P,hP,hd,hbound,transfer_energy J B D K P
    (fun j hj => (hP j hj).1.trans (hsub j (hJ hj))) hd
    (fun j hj x hx => hrel j (hJ hj) x ((hP j hj).1 hx)) ht hbudget⟩

#print axioms local_rep_sum_le
#print axioms weighted_collapse
#print axioms transfer_energy
#print axioms source_transfer

end SecondLevelBlockTransfer
