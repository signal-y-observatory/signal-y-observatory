import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace SignalY.Buckyball

/-! Encode x + yφ by (x,y), where φ² = φ + 1. The cage coordinates
below are three times the actual one-third edge truncation. -/

abbrev QPhi := ℤ × ℤ
abbrev Vec := QPhi × QPhi × QPhi
abbrev Ico := Fin 12
abbrev Corner := Ico × Ico

def vertices : List Vec := [((0,0),(-1,0),(0,-1)),
  ((0,0),(-1,0),(0,1)),
  ((0,0),(1,0),(0,-1)),
  ((0,0),(1,0),(0,1)),
  ((-1,0),(0,-1),(0,0)),
  ((-1,0),(0,1),(0,0)),
  ((1,0),(0,-1),(0,0)),
  ((1,0),(0,1),(0,0)),
  ((0,-1),(0,0),(-1,0)),
  ((0,-1),(0,0),(1,0)),
  ((0,1),(0,0),(-1,0)),
  ((0,1),(0,0),(1,0))]

def point (v : Ico) : Vec := vertices[v.val]!

def square (a : QPhi) : QPhi :=
  (a.1*a.1 + a.2*a.2, 2*a.1*a.2 + a.2*a.2)

def normSq (x : Vec) : QPhi := square x.1 + square x.2.1 + square x.2.2

def edge (a b : Ico) : Bool := decide (normSq (point b - point a) = (4,0))

def cornerList : List Corner := (List.finRange 12).flatMap fun a =>
  ((List.finRange 12).filter fun b => edge a b).map fun b => (a,b)

def corners : Finset Corner := Finset.univ.filter fun c => edge c.1 c.2

def bond (a b : Corner) : Bool :=
  (a.1 == b.2 && a.2 == b.1) ||
  (a.1 == b.1 && edge a.2 b.2)

def cageEdges : Finset (Corner × Corner) :=
  (corners.product corners).filter fun e => bond e.1 e.2

def fold (a b : Vec) : Vec := a + a + b

def carbon (c : Corner) : Vec := fold (point c.1) (point c.2)

def root : Corner := (0,2)

def expand (s : List Corner) : List Corner :=
  cornerList.filter fun c => s.contains c || s.any (fun x => bond x c)

def ball : ℕ → List Corner
  | 0 => [root]
  | n+1 => expand (ball n)

def pentagonLinks : List (Ico × List Ico) :=
  [(0,[2,8,4,6,10]),
   (1,[3,9,4,6,11]),
   (2,[0,8,5,7,10]),
   (3,[1,9,5,7,11]),
   (4,[0,6,1,9,8]),
   (5,[2,7,3,9,8]),
   (6,[0,4,1,11,10]),
   (7,[2,5,3,11,10]),
   (8,[0,2,5,9,4]),
   (9,[1,3,5,8,4]),
   (10,[0,2,7,11,6]),
   (11,[1,3,7,10,6])]

def triangles : List (Ico × Ico × Ico) :=
  (List.finRange 12).flatMap fun a =>
    (List.finRange 12).flatMap fun b =>
      ((List.finRange 12).filter fun c => decide (a < b ∧ b < c) &&
        edge a b && edge b c && edge c a).map fun c => (a,b,c)

def pentagons : List (List Corner) := pentagonLinks.map fun (v, ns) => ns.map (v, ·)

def hexagons : List (List Corner) :=
  triangles.map fun (a,b,c) => [(a,b),(b,a),(b,c),(c,b),(c,a),(a,c)]

def cycleEdges (p : List Corner) : List (Corner × Corner) :=
  p.zip (p.drop 1 ++ p.take 1)

def goodFace (size : ℕ) (p : List Corner) : Bool :=
  decide (p.length = size ∧ p.Nodup) && p.all (fun c => decide (c ∈ corners)) &&
  (cycleEdges p).all (fun e => bond e.1 e.2)

theorem icosahedral_degree :
    ∀ v : Ico, ((Finset.univ : Finset Ico).filter fun w => edge v w).card = 5 := by decide

theorem carbon_count : corners.card = 60 := by decide

theorem root_is_carbon : root ∈ corners := by decide

theorem carbon_positions_distinct : (cornerList.map carbon).Nodup := by decide

theorem cage_degree :
    ∀ c : Corner, c ∈ corners → (corners.filter fun d => bond c d).card = 3 := by decide

theorem oriented_bond_count : cageEdges.card = 180 := by decide

theorem pentagon_faces : pentagons.length = 12 ∧ pentagons.Nodup ∧
    pentagons.all (goodFace 5) = true := by decide

theorem hexagon_faces : hexagons.length = 20 ∧ hexagons.Nodup ∧
    hexagons.all (goodFace 6) = true := by decide

def radius0 : List Corner := [(0,2)]
def radius1 : List Corner := [(0,2),(0,8),(0,10),(2,0)]
def radius2 : List Corner := [(0,2),(0,4),(0,6),(0,8),(0,10),(2,0),(2,8),(2,10),(8,0),(10,0)]
def radius3 : List Corner := [(0,2),(0,4),(0,6),(0,8),(0,10),(2,0),(2,5),(2,7),(2,8),(2,10),(4,0),(6,0),(8,0),(8,2),(8,4),(10,0),(10,2),(10,6)]
def radius4 : List Corner := [(0,2),(0,4),(0,6),(0,8),(0,10),(2,0),(2,5),(2,7),(2,8),(2,10),(4,0),(4,6),(4,8),(5,2),(6,0),(6,4),(6,10),(7,2),(8,0),(8,2),(8,4),(8,5),(8,9),(10,0),(10,2),(10,6),(10,7),(10,11)]
def radius5 : List Corner := [(0,2),(0,4),(0,6),(0,8),(0,10),(2,0),(2,5),(2,7),(2,8),(2,10),(4,0),(4,1),(4,6),(4,8),(4,9),(5,2),(5,7),(5,8),(6,0),(6,1),(6,4),(6,10),(6,11),(7,2),(7,5),(7,10),(8,0),(8,2),(8,4),(8,5),(8,9),(9,8),(10,0),(10,2),(10,6),(10,7),(10,11),(11,10)]
def radius6 : List Corner := [(0,2),(0,4),(0,6),(0,8),(0,10),(1,4),(1,6),(2,0),(2,5),(2,7),(2,8),(2,10),(4,0),(4,1),(4,6),(4,8),(4,9),(5,2),(5,3),(5,7),(5,8),(5,9),(6,0),(6,1),(6,4),(6,10),(6,11),(7,2),(7,3),(7,5),(7,10),(7,11),(8,0),(8,2),(8,4),(8,5),(8,9),(9,4),(9,5),(9,8),(10,0),(10,2),(10,6),(10,7),(10,11),(11,6),(11,7),(11,10)]
def radius7 : List Corner := [(0,2),(0,4),(0,6),(0,8),(0,10),(1,4),(1,6),(1,9),(1,11),(2,0),(2,5),(2,7),(2,8),(2,10),(3,5),(3,7),(4,0),(4,1),(4,6),(4,8),(4,9),(5,2),(5,3),(5,7),(5,8),(5,9),(6,0),(6,1),(6,4),(6,10),(6,11),(7,2),(7,3),(7,5),(7,10),(7,11),(8,0),(8,2),(8,4),(8,5),(8,9),(9,1),(9,3),(9,4),(9,5),(9,8),(10,0),(10,2),(10,6),(10,7),(10,11),(11,1),(11,3),(11,6),(11,7),(11,10)]
def radius8 : List Corner := [(0,2),(0,4),(0,6),(0,8),(0,10),(1,3),(1,4),(1,6),(1,9),(1,11),(2,0),(2,5),(2,7),(2,8),(2,10),(3,5),(3,7),(3,9),(3,11),(4,0),(4,1),(4,6),(4,8),(4,9),(5,2),(5,3),(5,7),(5,8),(5,9),(6,0),(6,1),(6,4),(6,10),(6,11),(7,2),(7,3),(7,5),(7,10),(7,11),(8,0),(8,2),(8,4),(8,5),(8,9),(9,1),(9,3),(9,4),(9,5),(9,8),(10,0),(10,2),(10,6),(10,7),(10,11),(11,1),(11,3),(11,6),(11,7),(11,10)]
def radius9 : List Corner := [(0,2),(0,4),(0,6),(0,8),(0,10),(1,3),(1,4),(1,6),(1,9),(1,11),(2,0),(2,5),(2,7),(2,8),(2,10),(3,1),(3,5),(3,7),(3,9),(3,11),(4,0),(4,1),(4,6),(4,8),(4,9),(5,2),(5,3),(5,7),(5,8),(5,9),(6,0),(6,1),(6,4),(6,10),(6,11),(7,2),(7,3),(7,5),(7,10),(7,11),(8,0),(8,2),(8,4),(8,5),(8,9),(9,1),(9,3),(9,4),(9,5),(9,8),(10,0),(10,2),(10,6),(10,7),(10,11),(11,1),(11,3),(11,6),(11,7),(11,10)]

theorem ball_radius0 : ball 0 = radius0 := by
  rfl

theorem ball_radius1 : ball 1 = radius1 := by
  change expand (ball 0) = radius1
  rw [ball_radius0]
  decide

theorem ball_radius2 : ball 2 = radius2 := by
  change expand (ball 1) = radius2
  rw [ball_radius1]
  decide

theorem ball_radius3 : ball 3 = radius3 := by
  change expand (ball 2) = radius3
  rw [ball_radius2]
  decide

theorem ball_radius4 : ball 4 = radius4 := by
  change expand (ball 3) = radius4
  rw [ball_radius3]
  decide

theorem ball_radius5 : ball 5 = radius5 := by
  change expand (ball 4) = radius5
  rw [ball_radius4]
  decide

theorem ball_radius6 : ball 6 = radius6 := by
  change expand (ball 5) = radius6
  rw [ball_radius5]
  decide

theorem ball_radius7 : ball 7 = radius7 := by
  change expand (ball 6) = radius7
  rw [ball_radius6]
  decide

theorem ball_radius8 : ball 8 = radius8 := by
  change expand (ball 7) = radius8
  rw [ball_radius7]
  decide

theorem ball_radius9 : ball 9 = radius9 := by
  change expand (ball 8) = radius9
  rw [ball_radius8]
  decide

theorem lists_exact_carbon_vertices : cornerList.toFinset = corners := by decide

theorem ball_counts : (List.range 10).map (fun t => (ball t).length) =
    [1,4,10,18,28,38,48,56,59,60] := by
  change [(ball 0).length,(ball 1).length,(ball 2).length,(ball 3).length,(ball 4).length,(ball 5).length,(ball 6).length,(ball 7).length,(ball 8).length,(ball 9).length] = [1,4,10,18,28,38,48,56,59,60]
  rw [ball_radius0,ball_radius1,ball_radius2,ball_radius3,ball_radius4,ball_radius5,ball_radius6,ball_radius7,ball_radius8,ball_radius9]
  decide

theorem saturates_at_nine : ball 9 = cornerList := by
  rw [ball_radius9]
  decide

def sameUndirected (a b : Corner × Corner) : Bool :=
  a == b || a == (b.2,b.1)

def allFaceEdges : List (Corner × Corner) := (pentagons ++ hexagons).flatMap cycleEdges

def listedBonds : List (Corner × Corner) :=
  cornerList.flatMap fun a => (cornerList.filter (bond a)).map fun b => (a,b)

theorem face_incidence_two :
    listedBonds.all (fun e => (allFaceEdges.filter (sameUndirected e)).length == 2) = true := by decide

theorem fold_bonds_have_same_ideal_length :
    listedBonds.all (fun e => decide (normSq (carbon e.2 - carbon e.1) = (4,0))) = true := by decide

theorem expansion_membership (s : List Corner) (v : Corner) :
    v ∈ expand s ↔ v ∈ cornerList ∧ (v ∈ s ∨ ∃ u ∈ s, bond u v = true) := by
  simp [expand, Bool.or_eq_true, List.any_eq_true]

/-- Exact paths on the fixed cage graph; no outside shortcut is allowed. -/
inductive Reach : ℕ → Corner → Prop
  | zero : Reach 0 root
  | keep {t : ℕ} {v : Corner} : Reach t v → Reach (t+1) v
  | step {t : ℕ} {u v : Corner} :
      Reach t u → v ∈ cornerList → bond u v = true → Reach (t+1) v

theorem reachable_is_carbon {t : ℕ} {v : Corner} (h : Reach t v) : v ∈ cornerList := by
  induction h with
  | zero => decide
  | keep _ ih => exact ih
  | step _ hm _ _ => exact hm

theorem graph_ball_exact (t : ℕ) (v : Corner) : v ∈ ball t ↔ Reach t v := by
  induction t generalizing v with
  | zero =>
      constructor
      · intro h
        have hv : v = root := by simpa [ball] using h
        subst v
        exact Reach.zero
      · intro h
        cases h
        simp [ball]
  | succ t ih =>
      change v ∈ expand (ball t) ↔ Reach (t+1) v
      rw [expansion_membership]
      constructor
      · rintro ⟨hv, hp | ⟨u, hu, he⟩⟩
        · exact Reach.keep ((ih _).mp hp)
        · exact Reach.step ((ih _).mp hu) hv he
      · intro h
        cases h with
        | keep h => exact ⟨reachable_is_carbon h, Or.inl ((ih _).mpr h)⟩
        | step h hv e => exact ⟨hv, Or.inr ⟨_,(ih _).mpr h,e⟩⟩

theorem fold_translation (a b t : Vec) :
    fold (a+t) (b+t) = fold a b + (t+t+t) := by unfold fold; abel

theorem translated_lock (a b t : Vec) :
    (b+t) - (a+t) = b-a := by abel

theorem cage_fold_keeps_lock (a b : Corner) (t : Vec) :
    fold (point b.1+t) (point b.2+t) - fold (point a.1+t) (point a.2+t) =
      carbon b - carbon a := by
  rw [fold_translation, fold_translation]
  exact translated_lock _ _ _

theorem folded_displacement_tracks_both_inputs (a b : Corner) :
    carbon b - carbon a =
      (point b.1 - point a.1) + (point b.1 - point a.1) +
      (point b.2 - point a.2) := by
  unfold carbon fold
  abel

/-- First-coordinate projection keeps the same reading for distinct corners. -/
theorem projection_requires_witness :
    ((0,2) : Corner) ∈ corners ∧ ((1,3) : Corner) ∈ corners ∧
    carbon (0,2) ≠ carbon (1,3) ∧ (carbon (0,2)).1 = (carbon (1,3)).1 := by decide

theorem reversed_bonds_need_not_share_displacement :
    bond (0,2) (2,0) = true ∧ bond (2,0) (0,2) = true ∧
    carbon (2,0) - carbon (0,2) ≠ carbon (0,2) - carbon (2,0) := by decide

end SignalY.Buckyball
#print axioms SignalY.Buckyball.reachable_is_carbon
#print axioms SignalY.Buckyball.graph_ball_exact

#print axioms SignalY.Buckyball.icosahedral_degree
#print axioms SignalY.Buckyball.carbon_count
#print axioms SignalY.Buckyball.root_is_carbon
#print axioms SignalY.Buckyball.carbon_positions_distinct
#print axioms SignalY.Buckyball.cage_degree
#print axioms SignalY.Buckyball.oriented_bond_count
#print axioms SignalY.Buckyball.pentagon_faces
#print axioms SignalY.Buckyball.hexagon_faces
#print axioms SignalY.Buckyball.ball_radius0
#print axioms SignalY.Buckyball.ball_radius1
#print axioms SignalY.Buckyball.ball_radius2
#print axioms SignalY.Buckyball.ball_radius3
#print axioms SignalY.Buckyball.ball_radius4
#print axioms SignalY.Buckyball.ball_radius5
#print axioms SignalY.Buckyball.ball_radius6
#print axioms SignalY.Buckyball.ball_radius7
#print axioms SignalY.Buckyball.ball_radius8
#print axioms SignalY.Buckyball.ball_radius9
#print axioms SignalY.Buckyball.lists_exact_carbon_vertices
#print axioms SignalY.Buckyball.ball_counts
#print axioms SignalY.Buckyball.saturates_at_nine
#print axioms SignalY.Buckyball.face_incidence_two
#print axioms SignalY.Buckyball.fold_bonds_have_same_ideal_length
#print axioms SignalY.Buckyball.expansion_membership
#print axioms SignalY.Buckyball.fold_translation
#print axioms SignalY.Buckyball.translated_lock
#print axioms SignalY.Buckyball.cage_fold_keeps_lock
#print axioms SignalY.Buckyball.folded_displacement_tracks_both_inputs
#print axioms SignalY.Buckyball.projection_requires_witness
#print axioms SignalY.Buckyball.reversed_bonds_need_not_share_displacement
