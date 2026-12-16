import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Abel

open Set

namespace SignalY.NeighborhoodGrowth

variable {S G H : Type*} [AddCommGroup G] [AddCommGroup H]

def displacement (step : S → G) (w : List S) : G := (w.map step).sum

def Ball (step : S → G) (a : G) (r : ℕ) : Set G :=
  {b | ∃ w : List S, w.length ≤ r ∧ a + displacement step w = b}

inductive StepWalk (step : S → G) : G → G → ℕ → Prop
  | nil (a : G) : StepWalk step a a 0
  | cons {a b : G} {k : ℕ} (d : S) :
      StepWalk step (a + step d) b k → StepWalk step a b (k+1)

theorem word_walk (step : S → G) (a : G) (w : List S) :
    StepWalk step a (a + displacement step w) w.length := by
  induction w generalizing a with
  | nil => simpa [displacement] using (StepWalk.nil (step := step) a)
  | cons d w ih =>
      simpa [displacement, add_assoc] using StepWalk.cons d (ih (a + step d))

theorem walk_word (step : S → G) {a b : G} {k : ℕ} (p : StepWalk step a b k) :
    ∃ w : List S, w.length=k ∧ a + displacement step w = b := by
  induction p with
  | nil a => exact ⟨[], rfl, by simp [displacement]⟩
  | @cons a b k d q ih =>
      obtain ⟨w,hw,h⟩ := ih
      exact ⟨d :: w, by simp [hw], by simpa [displacement, add_assoc] using h⟩

theorem ball_walk_iff (step : S → G) (a b : G) (r : ℕ) :
    b ∈ Ball step a r ↔ ∃ k ≤ r, StepWalk step a b k := by
  constructor
  · rintro ⟨w, h, rfl⟩
    exact ⟨w.length, h, word_walk step a w⟩
  · rintro ⟨k, h, p⟩
    obtain ⟨w, rfl, hb⟩ := walk_word step p
    exact ⟨w, h, hb⟩

theorem anchored_ball (step : S → G) (A : G) (r : ℕ) :
    Ball step A r = (fun x => A + x) '' Ball step 0 r := by
  ext b
  constructor
  · rintro ⟨w, hw, hb⟩
    exact ⟨displacement step w, ⟨w, hw, zero_add _⟩, hb⟩
  · rintro ⟨b, ⟨w, hw, hb⟩, rfl⟩
    exact ⟨w, hw, congrArg (A+·) (by simpa using hb)⟩

theorem shift_locked_movement (step : S → G) (A r : G) (w : List S) :
    ((A+r)+displacement step w) - (A+displacement step w) = r := by abel

theorem projection_displacement (step : S → G) (f : G →+ H) (w : List S) :
    f (displacement step w) = displacement (fun x => f (step x)) w := by
  induction w with
  | nil => simp [displacement]
  | cons x xs ih => simp [displacement] at ih ⊢; exact ih

theorem projection_preserves_lock (f : G →+ H) (A B : G) :
    f B - f A = f (B - A) := (map_sub f B A).symm

theorem projection_ball_surjective (step : S → G) (f : G →+ H) (A : G) (r : ℕ) :
    f '' Ball step A r = Ball (fun x => f (step x)) (f A) r := by
  ext y
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by rw [map_add, projection_displacement]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨A + displacement step w, ⟨w, hw, rfl⟩, by rw [map_add, projection_displacement]⟩

def boundedEndpoints {K : Type*} [DecidableEq K] [AddGroup K]
    (s : Finset K) : ℕ → Finset K
  | 0 => {0}
  | n+1 => insert 0 (s.biUnion fun d => (boundedEndpoints s n).image (d+·))

theorem enumerate_ball {K : Type*} [DecidableEq K] [AddCommGroup K]
    (s : Finset K) (r : ℕ) (x : K) :
    x ∈ boundedEndpoints s r ↔ x ∈ Ball (fun a : s => (a : K)) 0 r := by
  induction r generalizing x with
  | zero =>
      constructor
      · intro h
        have hx : x=0 := by simpa [boundedEndpoints] using h
        subst x
        exact ⟨[], by simp, by simp [displacement]⟩
      · rintro ⟨w, hw, hb⟩
        have e : w=[] := List.length_eq_zero_iff.mp (by omega)
        subst w
        simp [boundedEndpoints, displacement] at hb ⊢
        exact hb.symm
  | succ r ih =>
      change x ∈ insert 0 (s.biUnion fun d => (boundedEndpoints s r).image (d+·)) ↔ _
      rw [Finset.mem_insert, Finset.mem_biUnion]
      constructor
      · rintro (rfl | ⟨d,hd,dy⟩)
        · exact ⟨[], by simp, by simp [displacement]⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp dy
          obtain ⟨w,hw,hx⟩ := (ih y).mp hy
          exact ⟨⟨d,hd⟩ :: w, by simpa using Nat.succ_le_succ hw,
            by simp [displacement, ←hx]⟩
      · rintro ⟨w, hw, hb⟩
        cases w with
        | nil => left; simpa [displacement] using hb.symm
        | cons d w =>
          right
          refine ⟨d, d.property, Finset.mem_image.mpr ⟨displacement (fun a : s => (a : K)) w, ?_, ?_⟩⟩
          · exact (ih _).mpr ⟨w, by simp at hw; omega, zero_add _⟩
          · simpa [displacement] using hb

def intSteps : Finset (ℤ × ℤ) := {(1,0),(-1,0),(0,1),(0,-1)}
def ternarySteps : Finset (ZMod 3 × ZMod 3) := {(1,0),(-1,0),(0,1),(0,-1)}

theorem integer_plane_ball_counts :
    (boundedEndpoints intSteps 0).card = 1 ∧
    (boundedEndpoints intSteps 1).card = 5 ∧
    (boundedEndpoints intSteps 2).card = 13 ∧
    (boundedEndpoints intSteps 3).card = 25 := by decide

theorem ternary_plane_ball_counts :
    (boundedEndpoints ternarySteps 0).card = 1 ∧
    (boundedEndpoints ternarySteps 1).card = 5 ∧
    (boundedEndpoints ternarySteps 2).card = 9 ∧
    (boundedEndpoints ternarySteps 3).card = 9 := by decide

theorem ternary_plane_saturates_at_two :
    ∀ x : ZMod 3 × ZMod 3, x ∈ boundedEndpoints ternarySteps 2 := by decide

def mod3 : (ℤ × ℤ) →+ (ZMod 3 × ZMod 3) where
  toFun x := (x.1, x.2)
  map_zero' := by simp
  map_add' := by intro x y; simp

theorem reduction_shortens_a_move :
    ((2,0) : ℤ × ℤ) ∉ boundedEndpoints intSteps 1 ∧
    ((2,0) : ℤ × ℤ) ∈ boundedEndpoints intSteps 2 ∧
    mod3 (2,0) ∈ boundedEndpoints ternarySteps 1 ∧
    mod3 (2,0) = mod3 (-1,0) := by decide

end SignalY.NeighborhoodGrowth

#print axioms SignalY.NeighborhoodGrowth.word_walk
#print axioms SignalY.NeighborhoodGrowth.walk_word
#print axioms SignalY.NeighborhoodGrowth.ball_walk_iff
#print axioms SignalY.NeighborhoodGrowth.anchored_ball
#print axioms SignalY.NeighborhoodGrowth.shift_locked_movement
#print axioms SignalY.NeighborhoodGrowth.projection_displacement
#print axioms SignalY.NeighborhoodGrowth.projection_preserves_lock
#print axioms SignalY.NeighborhoodGrowth.projection_ball_surjective
#print axioms SignalY.NeighborhoodGrowth.enumerate_ball
#print axioms SignalY.NeighborhoodGrowth.integer_plane_ball_counts
#print axioms SignalY.NeighborhoodGrowth.ternary_plane_ball_counts
#print axioms SignalY.NeighborhoodGrowth.ternary_plane_saturates_at_two
#print axioms SignalY.NeighborhoodGrowth.reduction_shortens_a_move
