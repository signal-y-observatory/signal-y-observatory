import Distinctions

/-!
# Direct upstream bridge replay
Run only inside sibarum/cott-lean at the pinned revision
51dad552dcc7aac188e2be00ad54a2771b06c104, using its own Lean 4.33.0
and Mathlib lockfile. This is NOT an import into the Signal Y build.
-/
namespace SignalY.CottDistinctionsReplay
open Distinctions

-- Refine the difference observation with the exact cancelled amount.
def signedReading (p : ℕ × ℕ) : ℤ × ℕ :=
  ((p.2 : ℤ) - p.1, min p.1 p.2)

theorem direct_difference_recovery : Function.Injective signedReading := by
  intro p q h
  apply Diff.kept.injective
  apply Prod.ext
  · have he := congrArg Prod.fst h
    change (p.2 : ℤ) - p.1 = (q.2 : ℤ) - q.1 at he
    change (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2
    omega
  · have he := congrArg (fun r : ℤ × ℕ => r.2) h
    exact he

theorem direct_difference_shift (a b t : ℕ) :
    signedReading (a+t,b+t) = ((b : ℤ)-a,min a b+t) := by
  apply Prod.ext
  · simp [signedReading]
  · change min (a+t) (b+t) = min a b+t
    omega

theorem direct_quotient_recovery (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0)
    (hv : Quot.value a b = Quot.value c d) (hr : Quot.residue a b = Quot.residue c d) :
    (a,b) = (c,d) := by
  obtain ⟨h1,h2⟩ := Quot.ext hb hd hv hr
  exact Prod.ext h1 h2

theorem direct_perspectives {N V : Type*} (G : Net N) (A : Reading V) :
    Meaningful G A ↔ Function.Injective (fun x : N => fun P : Perspective G A => P.val x) := by
  classical
  constructor
  · intro h x y he
    by_contra hn
    obtain ⟨P,hp⟩ := h x y hn
    exact hp (congrFun he P)
  · intro h x y hn
    by_contra he
    apply hn
    apply h
    funext P
    by_contra hp
    exact he ⟨P,hp⟩

theorem direct_fan_joint :
    Function.Injective (fun x : Fin 3 ⊕ Bool => fun P : Perspective (fan (Fin 3)) clock => P.val x) :=
  (direct_perspectives _ _).mp three_share.1

theorem direct_fan_single (P : Perspective (fan (Fin 3)) clock) :
    ¬ Function.Injective P.val := three_share.2 P

theorem direct_standpoint {N : Type*} {G : Net N} {x y : N} (h : x ≠ y) :
    ¬ Alike G x x y := fun e => h (alike_self e).symm

theorem direct_account_fiber {I : Type*} [Fintype I] [DecidableEq I] (x : I) :
    ∀ e e' : Bank.Entries I, e.entry x = e'.entry x → e.rest x = e'.rest x :=
  Bank.knows_rest x

theorem direct_trade_joint (t t' : Exchange.Trade) :
    (t.label .split .here,t.label .polarize .here) =
      (t'.label .split .here,t'.label .polarize .here) ↔
        t.dollars = t'.dollars ∧ t.euros = t'.euros := by
  constructor
  · intro h
    apply Exchange.Trade.both_determine
    intro o
    cases o
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨hd,he⟩
    simp [Exchange.Trade.label,hd,he]

theorem direct_opening_with_orientation (a b a' b' s p : ℚ)
    (h : Closes (ring ℚ) a b s p) (h' : Closes (ring ℚ) a' b' s p)
    (hr : b-a = b'-a') : a=a' ∧ b=b' := by
  obtain hsame | hswap := opening_settled h h'
  · exact ⟨hsame.1.symm,hsame.2.symm⟩
  · obtain ⟨ha,hb⟩ := hswap
    rw [ha,hb] at hr
    constructor <;> linarith

theorem direct_wiring_composition {K : Type*} [CommRing K] (m : K → K → K)
    {s t u : Ends} (f : Wiring s t) (g : Wiring t u) (a : s.Val K) (c : u.Val K) :
    (f.seq g).Allows m a c ↔ ∃ b : t.Val K, f.Allows m a b ∧ g.Allows m b c :=
  Iff.rfl

theorem direct_wiring_reverse {K : Type*} [CommRing K] (m : K → K → K)
    {s t : Ends} (f : Wiring s t) (a : s.Val K) (b : t.Val K) :
    f.back.Allows m b a ↔ f.Allows m a b := Iff.rfl

theorem direct_path_handoff {K : Type*} [Field K]
    (u v : Way K) (a c : K) :
    Way.Goes (u ++ v) a c ↔ ∃ b, Way.Goes u a b ∧ Way.Goes v b c :=
  Way.goes_append u v a c

theorem direct_blocked_root :
    (Way.trip Way.turned).form ((0 : ℚ),1) = 0 ∧ ¬ Way.Goes Way.turned 0 0 := by
  constructor
  · rw [Way.blocked.1]; norm_num
  · exact Way.blocked.2 0

theorem direct_spiral_alias :
    Spiral.SameWay 1 (Spiral.step ^ (8 : ℤ)) ∧
      Spiral.step ^ (0 : ℤ) ≠ Spiral.step ^ (8 : ℤ) := by
  constructor
  · exact (Spiral.spiral_sameWay 8).mpr dvd_rfl
  · intro h
    have he : (0 : ℤ) = 8 := Spiral.spiral_injective h
    norm_num at he

theorem direct_counted_zero_injective {a b c d : ℕ}
    (h : ZeroPower.kept (ZeroPower.zeroPow a b) = ZeroPower.kept (ZeroPower.zeroPow c d)) :
    a = c ∧ b = d := ZeroPower.zeroPow_injective h

theorem direct_bare_zero_loses_source (x : ℚ) : ZeroPower.Bare 1 1 x :=
  ZeroPower.bare_open (by decide) (by decide) x

theorem direct_memory_value {K : Type*} [Field K] (a b : Memory.Mem K) :
    (Memory.close a b).coeff 0 = a.coeff 0 + b.coeff 0 := Memory.close_value a b

theorem direct_memory_given_side {K : Type*} [Field K] {a a' b : Memory.Mem K}
    (h : Memory.close a b = Memory.close a' b) : a=a' := Memory.close_undo h

theorem direct_memory_grouping :
    Memory.close (Memory.close (Memory.num (1 : ℚ)) (Memory.num (-1))) (Memory.num 2) =
        Memory.num 2 + Memory.on 1 1 ∧
    Memory.close (Memory.num (1 : ℚ)) (Memory.close (Memory.num (-1)) (Memory.num 2)) =
        Memory.num 2 := Memory.grouping_matters (by norm_num) (by norm_num)


-- Quotient equality is exactly common-translation equivalence on integer pairs.
theorem direct_sameClosing_translation (p q : ℤ × ℤ) :
    SameClosing (· + ·) p q ↔ ∃ t : ℤ, (p.1+t,p.2+t) = q := by
  change p.1+q.2 = q.1+p.2 ↔ _
  constructor
  · intro h
    exact ⟨q.1-p.1,Prod.ext (by omega) (by omega)⟩
  · rintro ⟨t,h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp at h1 h2
    omega

theorem direct_sameClosing_rate (p q : ℚ × ℚ) (hp : p.2 ≠ 0) (hq : q.2 ≠ 0) :
    SameClosing (· * ·) p q ↔ p.1/p.2 = q.1/q.2 := by
  change p.1*q.2 = q.1*p.2 ↔ _
  constructor
  · intro h
    apply (div_eq_div_iff hp hq).2
    simpa [mul_comm] using h
  · intro h
    have he := (div_eq_div_iff hp hq).1 h
    simpa [mul_comm] using he

theorem direct_carries_diagram {K L : Type*} {f : K → L} {N : Nodes K} {M : Nodes L}
    (h : Carries f N M) (hf : Function.Bijective f) {s t : Ends}
    (w : Wiring s t) (x : s.Val K) (y : t.Val K) :
    w.Runs N x y ↔ w.Runs M (s.map f x) (t.map f y) :=
  Wiring.runs_carry h hf w x y

theorem direct_push_diagram {K L : Type*} {f : K → L} {N : Nodes K} {M : Nodes L}
    (h : Carries f N M) {s t : Ends} (w : Wiring s t)
    {x : s.Val K} {y : t.Val K} (hw : w.Runs N x y) :
    w.Runs M (s.map f x) (t.map f y) := Wiring.runs_push h w hw

theorem direct_closing_discriminant (a b s p : ℚ) (h : Closes (ring ℚ) a b s p) :
    (b-a)^2 = s^2 - 4*p := by
  obtain ⟨hs,hp⟩ := h
  change a+b=s at hs
  change a*b=p at hp
  rw [← hs,← hp]
  ring

theorem direct_root_unique {b x : ℝ} (hb : b ≠ 0) (hx : 0 < x) :
    ∃! a : ℝ, Raises a b x := by
  refine ⟨x ^ b⁻¹, root_exists hb hx, ?_⟩
  intro a ha
  exact root_settled hb (root_exists hb hx) ha

theorem direct_log_unique {a x : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hx : 0 < x) :
    ∃! b : ℝ, Raises a b x := by
  refine ⟨Real.logb a x,log_exists ha ha1 hx,?_⟩
  intro b hb
  exact log_settled ha1 (log_exists ha ha1 hx) hb

theorem direct_chain_translation {f : ℤ → ℤ}
    (h : ∀ n, f (n-1)+f (n+1)=f n) (n : ℤ) :
    f (n+6)=f n := chain_six_add h n

theorem direct_no_global_reading :
    ¬ ∃ v : Fin 3 → Fin 3 → ℚ, (∀ i, v i 0*v i 1*v i 2=1) ∧
      v 0 0*v 1 0*v 2 0=1 ∧ v 0 1*v 1 1*v 2 1=1 ∧
      v 0 2*v 1 2*v 2 2= -1 :=
  MagicSquare.no_values (by norm_num)

theorem direct_memory_grouping_distinct :
    Memory.close (Memory.close (Memory.num (1 : ℚ)) (Memory.num (-1))) (Memory.num 2) ≠
    Memory.close (Memory.num (1 : ℚ)) (Memory.close (Memory.num (-1)) (Memory.num 2)) := by
  rw [direct_memory_grouping.1,direct_memory_grouping.2]
  intro h
  have he := congrArg (fun (x : Memory.Mem ℚ) => x.coeff 1) h
  simp [Memory.num,Memory.on,HahnSeries.coeff_add,HahnSeries.coeff_single] at he

end SignalY.CottDistinctionsReplay

#print axioms SignalY.CottDistinctionsReplay.direct_difference_recovery
#print axioms SignalY.CottDistinctionsReplay.direct_difference_shift
#print axioms SignalY.CottDistinctionsReplay.direct_quotient_recovery
#print axioms SignalY.CottDistinctionsReplay.direct_perspectives
#print axioms SignalY.CottDistinctionsReplay.direct_fan_joint
#print axioms SignalY.CottDistinctionsReplay.direct_fan_single
#print axioms SignalY.CottDistinctionsReplay.direct_standpoint
#print axioms SignalY.CottDistinctionsReplay.direct_account_fiber
#print axioms SignalY.CottDistinctionsReplay.direct_trade_joint
#print axioms SignalY.CottDistinctionsReplay.direct_opening_with_orientation
#print axioms SignalY.CottDistinctionsReplay.direct_wiring_composition
#print axioms SignalY.CottDistinctionsReplay.direct_wiring_reverse
#print axioms SignalY.CottDistinctionsReplay.direct_path_handoff
#print axioms SignalY.CottDistinctionsReplay.direct_blocked_root
#print axioms SignalY.CottDistinctionsReplay.direct_spiral_alias
#print axioms SignalY.CottDistinctionsReplay.direct_counted_zero_injective
#print axioms SignalY.CottDistinctionsReplay.direct_bare_zero_loses_source
#print axioms SignalY.CottDistinctionsReplay.direct_memory_value
#print axioms SignalY.CottDistinctionsReplay.direct_memory_given_side
#print axioms SignalY.CottDistinctionsReplay.direct_memory_grouping
#print axioms SignalY.CottDistinctionsReplay.direct_sameClosing_translation
#print axioms SignalY.CottDistinctionsReplay.direct_sameClosing_rate
#print axioms SignalY.CottDistinctionsReplay.direct_carries_diagram
#print axioms SignalY.CottDistinctionsReplay.direct_push_diagram
#print axioms SignalY.CottDistinctionsReplay.direct_closing_discriminant
#print axioms SignalY.CottDistinctionsReplay.direct_root_unique
#print axioms SignalY.CottDistinctionsReplay.direct_log_unique
#print axioms SignalY.CottDistinctionsReplay.direct_chain_translation
#print axioms SignalY.CottDistinctionsReplay.direct_no_global_reading
#print axioms SignalY.CottDistinctionsReplay.direct_memory_grouping_distinct
