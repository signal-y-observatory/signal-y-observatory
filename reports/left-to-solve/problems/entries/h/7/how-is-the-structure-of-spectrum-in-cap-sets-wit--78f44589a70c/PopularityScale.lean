import PopularOffsetCover
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Popular offsets generate mixed energy. A finite chain of popularity
thresholds must stop expanding rapidly before exceeding its original
difference universe. The selected scale is fed into the checked graph
extraction and block cover. -/

namespace PopularityScale

open Finset
open MixedEnergyGraph PopularOffsetCover

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def offsetsAt (B C : Finset G) (x : G) : Finset G :=
  C.filter (fun q => x+q ∈ B)

theorem incidence_lower (B C : Finset G) {s : ℕ}
    (h : ∀ q ∈ C, s ≤ rep B q) :
    C.card*s ≤ ∑ x ∈ B, (offsetsAt B C x).card := by
  have he : (∑ q ∈ C, rep B q) = ∑ x ∈ B, (offsetsAt B C x).card := by
    change (∑ q ∈ C, (targets B B q).card) = _
    simp only [target_center_count,offsetsAt,card_filter]
    exact sum_comm
  rw [← he]
  calc
    _ = ∑ _q ∈ C, s := by simp
    _ ≤ _ := sum_le_sum h

theorem pair_count (B C : Finset G) :
    (∑ x ∈ B, (offsetsAt B C x).card^2) ≤ energy B C := by
  classical
  let w (x : G) (p : G × G) : ℕ :=
    if x+p.1 ∈ B ∧ x+p.2 ∈ B then 1 else 0
  have hx (x : G) : (offsetsAt B C x).card^2 = ∑ p ∈ C ×ˢ C, w x p := by
    have he : offsetsAt B C x ×ˢ offsetsAt B C x =
        (C ×ˢ C).filter (fun p => x+p.1 ∈ B ∧ x+p.2 ∈ B) := by
      ext p
      simp only [offsetsAt,mem_product,mem_filter]
      tauto
    rw [pow_two,← card_product,he,card_filter]
  have hp (p : G × G) : (∑ x ∈ B, w x p) ≤ rep B (diff p) := by
    let S := B.filter (fun x => x+p.1 ∈ B ∧ x+p.2 ∈ B)
    have hcard : (∑ x ∈ B, w x p) = S.card := (card_filter _ _).symm
    rw [hcard]
    apply card_le_card_of_injOn (fun x => x+p.1)
    · intro x hx
      have hh := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨hh.1,by change x+p.1-(p.1-p.2) ∈ B; simpa [sub_eq_add_neg,neg_add_rev,add_assoc,add_comm,add_left_comm] using hh.2⟩
    · intro x hx y hy he
      exact add_right_cancel he
  rw [energy_eq_sum]
  calc
    _ = ∑ x ∈ B, ∑ p ∈ C ×ˢ C, w x p := sum_congr rfl fun x _ => hx x
    _ = ∑ p ∈ C ×ˢ C, ∑ x ∈ B, w x p := sum_comm
    _ ≤ _ := sum_le_sum fun p _ => hp p

theorem energy_from_popularity (B C : Finset G) {P s : ℕ}
    (hB : B.Nonempty) (hsize : B.card ≤ P*s)
    (hpop : ∀ q ∈ C, s ≤ rep B q) :
    B.card*C.card^2 ≤ P^2*energy B C := by
  have hcs : (∑ x ∈ B, (offsetsAt B C x).card)^2 ≤
      B.card*(∑ x ∈ B, (offsetsAt B C x).card^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) B (fun _ => 1)
      (fun x => (offsetsAt B C x).card)
  have hlow := (Nat.pow_le_pow_left (incidence_lower B C hpop) 2).trans
    (hcs.trans (Nat.mul_le_mul_left _ (pair_count B C)))
  have hcancel : B.card*(B.card*C.card^2) ≤ B.card*(P^2*energy B C) := calc
    _ = (B.card*C.card)^2 := by ring
    _ ≤ ((P*s)*C.card)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hsize) _
    _ = P^2*(C.card*s)^2 := by ring
    _ ≤ P^2*(B.card*energy B C) := Nat.mul_le_mul_left _ hlow
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hcancel (card_pos.mpr hB)

def loss (P : ℕ) : ℕ → ℕ
  | 0 => P
  | i+1 => 2*(loss P i)^2

def pool (B : Finset G) (P : ℕ) : Finset G :=
  popular B (B.card/P+1)

theorem loss_pos {P : ℕ} (hP : 0<P) (i : ℕ) : 0<loss P i := by
  induction i with
  | zero => exact hP
  | succ i ih => exact Nat.mul_pos (by decide) (Nat.pow_pos ih)

theorem loss_ge_two {P : ℕ} (hP : 2≤P) (i : ℕ) : 2≤loss P i := by
  induction i with
  | zero => exact hP
  | succ i ih =>
    have hh : 1≤(loss P i)^2 := Nat.one_le_pow _ _ (by omega)
    change 2≤2*(loss P i)^2
    omega

theorem pool_nonempty (B : Finset G) (hB : B.Nonempty) {P : ℕ} (hP : 2≤P) :
    (pool B P).Nonempty := by
  obtain ⟨b,hb⟩ := hB
  have hrep : rep B 0 = B.card := by simp [rep,representations]
  have hlt := Nat.div_lt_self (card_pos.mpr ⟨b,hb⟩) (by omega : 1<P)
  refine ⟨0,mem_filter.mpr ⟨mem_image.mpr ⟨(b,b),mem_product.mpr ⟨hb,hb⟩,by simp [diff]⟩,?_⟩⟩
  rw [hrep]
  omega

theorem pool_bound (B : Finset G) (P : ℕ) : (pool B P).card ≤ B.card^2 := by
  unfold pool popular
  exact (card_le_card (filter_subset _ _)).trans (by simpa [pow_two] using
    (card_image_le (s := B ×ˢ B) (f := diff)))

theorem stable_growth (a : ℕ → ℕ) {R n M : ℕ} (hR : 0<R) (hn : 0<n)
    (hcap : a n ≤ M) (hstart : M ≤ R^n*a 0) :
    ∃ i<n, a (i+1) ≤ R*a i := by
  by_contra! h
  have hstep : ∀ j, j<n → R^(j+1)*a 0 < a (j+1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa using h 0 hj
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      have hmul := Nat.mul_lt_mul_of_pos_left hp hR
      calc
        _ = R*(R^(j+1)*a 0) := by rw [pow_succ]; ring
        _ < R*a (j+1) := hmul
        _ < _ := h (j+1) hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact (Nat.not_lt_of_ge (hcap.trans hstart)) (hstep j (by omega))

/-- The step  P -> 2P^2  keeps the same block and exactly matches the
    graph threshold when the popularity-derived energy loss is P^2. -/
theorem stable_pool (B : Finset G) {P R n : ℕ} (hR : 0<R) (hn : 0<n)
    (hgrowth : B.card^2 ≤ R^n*(pool B P).card) :
    ∃ i<n, (pool B (loss P (i+1))).card ≤ R*(pool B (loss P i)).card := by
  exact stable_growth (fun i => (pool B (loss P i)).card) hR hn
    (pool_bound B _) (by simpa [loss] using hgrowth)

#print axioms energy_from_popularity
#print axioms stable_pool

/-- At a stable popularity scale, the previous graph and covering
    lemmas apply without a separate mixed-energy assumption or relative
    pool bound. The source block stays fixed. Offsets are selected from
    the stable pool, not necessarily the initial higher-threshold pool. -/
theorem extract_at_stable_scale (B : Finset G) {P R n : ℕ}
    (hB : B.Nonempty) (hP : 2≤P) (hR : 0<R) (hn : 0<n)
    (hgrowth : B.card^2 ≤ R^n*(pool B P).card) :
    ∃ i<n, ∃ T ⊆ pool B (loss P i), ∃ X ⊆ B, ∃ D ⊆ B,
      (pool B (loss P i)).card ≤ 16*(loss P i)^2*T.card ∧
      (RestrictedGraphPaths.differences T).card ≤
        131072*(2*(loss P i)^2)^6*R^4*T.card ∧
      D ⊆ X.biUnion (fun x => SpectrumPieceExtraction.shift x T) ∧
      B.card ≤ 2*(loss P i)*D.card ∧ X.card*T.card ≤ 2*(loss P i)*B.card := by
  obtain ⟨i,hi,hstable⟩ := stable_pool B hR hn hgrowth
  let p := loss P i
  let C := pool B p
  let s := B.card/p+1
  have hp : 0<p := loss_pos (by omega) i
  have hC : C.Nonempty := pool_nonempty B hB (loss_ge_two hP i)
  have hsize : B.card ≤ p*s := by
    have hmod := Nat.mod_lt B.card hp
    have hdiv := Nat.mod_add_div B.card p
    dsimp [s]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hpop : ∀ q ∈ C, s ≤ rep B q := fun q hq => (mem_filter.mp hq).2
  have hE := energy_from_popularity B C hB hsize hpop
  have hpool : (popular B (MixedEnergyGraph.threshold B (p^2))).card ≤ R*C.card := hstable
  obtain ⟨T,hT,X,hX,D,hD,hkeep,hdiff,hcover,hmass,hcount⟩ :=
    extract_and_cover B C hB hC (Nat.pow_pos hp) hp hE hpool hpop hsize
  exact ⟨i,hi,T,hT,X,hX,D,hD,hkeep,hdiff,hcover,hmass,hcount⟩

#print axioms extract_at_stable_scale

/-- The price of lowering the threshold is explicit at every step. -/
theorem loss_exact (P i : ℕ) : 2*loss P i = (2*P)^(2^i) := by
  induction i with
  | zero => simp [loss]
  | succ i ih =>
    calc
      _ = (2*loss P i)^2 := by simp [loss]; ring
      _ = ((2*P)^(2^i))^2 := by rw [ih]
      _ = _ := by rw [← pow_mul,pow_succ 2 i]

#print axioms loss_exact

theorem pool_mono (B : Finset G) {p q : ℕ} (hp : 0<p) (hle : p≤q) :
    pool B p ⊆ pool B q := by
  intro x hx
  obtain ⟨hmem,hrep⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hmem,(Nat.add_le_add_right (Nat.div_le_div_left hle hp) 1).trans hrep⟩

theorem loss_ge_initial {P : ℕ} (hP : 0<P) (i : ℕ) : P≤loss P i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hp := loss_pos hP i
    have hh : loss P i ≤ (loss P i)^2 := by
      rw [pow_two]
      simpa using Nat.mul_le_mul_left (loss P i) (by omega : 1≤loss P i)
    change P ≤ 2*(loss P i)^2
    omega

theorem initial_pool_le_stable (B : Finset G) {P : ℕ} (hP : 0<P) (i : ℕ) :
    pool B P ⊆ pool B (loss P i) :=
  pool_mono B hP (loss_ge_initial hP i)

#print axioms initial_pool_le_stable

end PopularityScale
