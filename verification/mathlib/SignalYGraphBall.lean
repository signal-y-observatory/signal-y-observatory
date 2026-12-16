import NeighborhoodGrowth

/-! The focused graph-ball proof lane. Reachability forgets which word was used;
an admitted record carries one exact word and binds the observed endpoint. -/

namespace SignalY.GraphBall

open NeighborhoodGrowth

variable {S T G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A retained labeled path with its explicit finite budget. -/
structure RecordedMove (S : Type*) (budget : ℕ) where
  word : List S
  within : word.length ≤ budget

def RecordedMove.anchor (step : S → G) (a : G) {t : ℕ} (w : RecordedMove S t) : G :=
  a + displacement step w.word

def RecordedMove.pair (step : S → G) (a r : G) {t : ℕ} (w : RecordedMove S t) : G × G :=
  (w.anchor step a, w.anchor step a + r)

theorem pair_keeps_lock (step : S → G) (a r : G) {t : ℕ} (w : RecordedMove S t) :
    (w.pair step a r).2 - (w.pair step a r).1 = r := by
  simp [RecordedMove.pair]

theorem anchor_in_ball (step : S → G) (a : G) {t : ℕ} (w : RecordedMove S t) :
    w.anchor step a ∈ Ball step a t :=
  ⟨w.word, w.within, rfl⟩

theorem budget_monotone (step : S → G) (a : G) {t u : ℕ} (h : t ≤ u) :
    Ball step a t ⊆ Ball step a u := by
  intro b hb
  obtain ⟨w,hw,hb⟩ := hb
  exact ⟨w,hw.trans h,hb⟩

theorem translate_ball_iff (step : S → G) (a b d : G) (t : ℕ) :
    b + d ∈ Ball step (a + d) t ↔ b ∈ Ball step a t := by
  constructor
  · rintro ⟨w,hw,he⟩
    have h : (a + displacement step w) + d = b + d := by
      calc _ = (a + d) + displacement step w := by abel
           _ = b + d := he
    exact ⟨w,hw,add_right_cancel h⟩
  · rintro ⟨w,hw,he⟩
    refine ⟨w,hw,?_⟩
    calc (a+d) + displacement step w = (a + displacement step w) + d := by abel
         _ = b+d := congrArg (·+d) he

/-- Relabel an old word when its steps are still permitted in a larger alphabet. -/
theorem extra_moves_keep_reach (step : S → G) (larger : T → G) (embed : S → T)
    (h : ∀ x, larger (embed x) = step x) (a : G) (t : ℕ) :
    Ball step a t ⊆ Ball larger a t := by
  intro b hb
  obtain ⟨w,hw,rfl⟩ := hb
  refine ⟨w.map embed, by simpa using hw, ?_⟩
  congr 1
  simp [displacement, List.map_map, Function.comp_def, h]

/-- Possible exact anchors compatible with one projected reading. -/
def ResidueFiber (step : S → G) (f : G →+ H) (a : G) (t : ℕ) (seen : H) : Set G :=
  {b | b ∈ Ball step a t ∧ f b = seen}

/-- Bounded exact path plus the endpoint and its observed residue binding.
This models the explicit checks in this additive carrier, not all repository gates. -/
structure Admission (step : S → G) (f : G →+ H) (a : G) (t : ℕ) (b : G) (seen : H) where
  witness : RecordedMove S t
  endpoint : witness.anchor step a = b
  residue : f b = seen

theorem admitted_three_accounts (step : S → G) (f : G →+ H) (a r : G)
    (t : ℕ) (b : G) (seen : H) (w : Admission step f a t b seen) :
    (w.witness.pair step a r).2 - (w.witness.pair step a r).1 = r ∧
    w.witness.anchor step a = b ∧ b ∈ ResidueFiber step f a t seen := by
  refine ⟨pair_keeps_lock step a r _, w.endpoint, ?_, w.residue⟩
  rw [← w.endpoint]
  exact anchor_in_ball step a _

theorem fiber_iff_possible_admission (step : S → G) (f : G →+ H)
    (a : G) (t : ℕ) (seen : H) (b : G) :
    b ∈ ResidueFiber step f a t seen ↔ Nonempty (Admission step f a t b seen) := by
  constructor
  · rintro ⟨⟨w,hw,he⟩,hf⟩
    exact ⟨⟨⟨w,hw⟩,he,hf⟩⟩
  · rintro ⟨w⟩
    exact (admitted_three_accounts step f a 0 t b seen w).2.2

theorem residue_injective_recovery (step : S → G) (f : G →+ H) (a : G) (t : ℕ)
    (hf : Set.InjOn f (Ball step a t)) {seen : H} {b c : G}
    (hb : b ∈ ResidueFiber step f a t seen) (hc : c ∈ ResidueFiber step f a t seen) :
    b = c :=
  hf hb.1 hc.1 (hb.2.trans hc.2.symm)

theorem recorded_projection (step : S → G) (f : G →+ H) (a r : G)
    {t : ℕ} (w : RecordedMove S t) :
    (w.pair (fun x => f (step x)) (f a) (f r)).1 = f (w.pair step a r).1 ∧
    (w.pair (fun x => f (step x)) (f a) (f r)).2 = f (w.pair step a r).2 := by
  simp [RecordedMove.pair, RecordedMove.anchor, map_add, projection_displacement]

theorem mod_three_ambiguous_anchor :
    ∃ x y : ℤ × ℤ, x ≠ y ∧ x ∈ ResidueFiber (fun s : intSteps => s.val) mod3 0 2 (mod3 (2,0)) ∧
      y ∈ ResidueFiber (fun s : intSteps => s.val) mod3 0 2 (mod3 (2,0)) := by
  refine ⟨(2,0),(-1,0),by decide,⟨?_,rfl⟩,⟨?_,?_⟩⟩
  · exact (enumerate_ball _ _ _).mp (by decide)
  · exact (enumerate_ball _ _ _).mp (by decide)
  · decide

end SignalY.GraphBall

#print axioms SignalY.GraphBall.pair_keeps_lock
#print axioms SignalY.GraphBall.anchor_in_ball
#print axioms SignalY.GraphBall.budget_monotone
#print axioms SignalY.GraphBall.translate_ball_iff
#print axioms SignalY.GraphBall.extra_moves_keep_reach
#print axioms SignalY.GraphBall.admitted_three_accounts
#print axioms SignalY.GraphBall.fiber_iff_possible_admission
#print axioms SignalY.GraphBall.residue_injective_recovery
#print axioms SignalY.GraphBall.recorded_projection
#print axioms SignalY.GraphBall.mod_three_ambiguous_anchor
