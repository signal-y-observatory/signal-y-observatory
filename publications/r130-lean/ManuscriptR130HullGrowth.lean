import SignalY.AffineStageGrowth

/-! R130 physical p. 29. We use the project's existing Word, wordThird,
    and Iterate, not a parallel implementation of affine closure. -/
namespace SignalY.Manuscript.R130.HullGrowth
open SignalY.Recovery SignalY.AffineLattice SignalY.RecursiveAffine
open Tracework.RecursiveGrowth

def walk {G : Type} (add : G → G → G) (d : G) : Nat → G → G
  | 0, x => x
  | n+1, x => add (walk add d n x) d

theorem walk_as_add {G : Type} (add : G → G → G) (z : G)
    (rid : ∀ x, add x z = x) (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (d : G) (n : Nat) (x : G) :
    walk add d n x = add x (walk add d n z) := by
  induction n with
  | zero => exact (rid x).symm
  | succ n ih =>
    change add (walk add d n x) d = add x (add (walk add d n z) d)
    rw [ih, assoc]

theorem characteristic_translation {G : Type} (add : G → G → G) (z : G)
    (rid : ∀ x, add x z = x) (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (p : Nat) (characteristic : ∀ d, walk add d p z = z) (d x : G) :
    walk add d p x = x := by
  rw [walk_as_add add z rid assoc, characteristic, rid]

theorem ternary_third_power {n : Nat} (d x : Space n) :
    (fun i => ((x i + d i) + d i) + d i) = x := by
  funext i
  exact (by decide : ∀ a b : Fin 3, ((a+b)+b)+b=a) (x i) (d i)

def wordCode (w : Word 2) : Fin 9 := ⟨encode 2 w, bounded 2 w⟩
def decodeCode (i : Fin 9) : Word 2 := decode 2 i.val
def thirdCode (i j : Fin 9) : Fin 9 := wordCode (wordThird (decodeCode i) (decodeCode j))

theorem decode_wordCode (w : Word 2) : decodeCode (wordCode w) = w := recover 2 w

def stageCodes : Nat → List (Fin 9)
  | 0 => [0,1,3]
  | k+1 => let xs := stageCodes k
           xs ++ xs.flatMap (fun i => xs.map (thirdCode i))

def codedStage (k : Nat) (w : Word 2) : Prop :=
  ∃ i ∈ stageCodes k, decodeCode i = w

def seeds (w : Word 2) : Prop := codedStage 0 w

theorem stage_correspondence (k : Nat) (w : Word 2) :
    Iterate seeds k w ↔ codedStage k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    change Saturate (Iterate seeds k) w ↔ codedStage (k+1) w
    constructor
    · rintro (h | ⟨a,b,ha,hb,he⟩)
      · obtain ⟨i,hi,h⟩ := (ih w).mp h
        exact ⟨i,List.mem_append.mpr (Or.inl hi),h⟩
      · obtain ⟨i,hi,rfl⟩ := (ih a).mp ha
        obtain ⟨j,hj,rfl⟩ := (ih b).mp hb
        refine ⟨thirdCode i j,List.mem_append.mpr (Or.inr ?_),?_⟩
        · exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
        · exact (decode_wordCode _).trans he
    · rintro ⟨k',hk',he⟩
      rcases List.mem_append.mp hk' with hi | hij
      · exact Or.inl ((ih w).mpr ⟨k',hi,he⟩)
      · obtain ⟨i,hi,hmap⟩ := List.mem_flatMap.mp hij
        obtain ⟨j,hj,ej⟩ := List.mem_map.mp hmap
        exact Or.inr ⟨decodeCode i,decodeCode j,(ih _).mpr ⟨i,hi,rfl⟩,
          (ih _).mpr ⟨j,hj,rfl⟩,(decode_wordCode _).symm.trans ((congrArg decodeCode ej).trans he)⟩

def distinctStageCount (k : Nat) : Nat :=
  ((List.finRange 9).filter (fun i => (stageCodes k).contains i)).length

theorem stage_counts : distinctStageCount 0 = 3 ∧ distinctStageCount 1 = 6 ∧
    distinctStageCount 2 = 9 := by decide

theorem full_after_two (w : Word 2) : Iterate seeds 2 w := by
  have h : ∀ i : Fin 9, i ∈ stageCodes 2 := by decide
  exact (stage_correspondence 2 w).mpr ⟨wordCode w,h _,decode_wordCode w⟩

theorem full_hull (w : Word 2) : Hull seeds w :=
  iterate_sound seeds 2 w (full_after_two w)

theorem projected_hull_full (v : Word 1) :
    SignalY.AffineProjection.Image 1 1 (Hull seeds) v := by
  rcases v with ⟨a,u⟩
  cases u
  exact ⟨(a, (0, ())), full_hull _, rfl⟩

/-- Full two-coordinate hull is retained before truncation. The projection
    is onto the full one-coordinate hull, with an explicit collision. -/
theorem projection_loses_direction :
    Hull seeds (decode 2 0) ∧ Hull seeds (decode 2 3) ∧
    decode 2 0 ≠ decode 2 3 ∧
    truncate 1 1 (decode 2 0) = truncate 1 1 (decode 2 3) := by
  refine ⟨full_hull _,full_hull _,?_,rfl⟩
  intro e
  have h := congrArg (encode 2) e
  change (0 : Nat) = 3 at h
  omega

theorem hull_insert_eq_iff {n : Nat} (S : Word n → Prop) (b : Word n) :
    Hull (fun x => S x ∨ x=b) = Hull S ↔ Hull S b := by
  constructor
  · intro h
    rw [← h]
    exact extensive _ _ (Or.inr rfl)
  · intro hb
    funext x
    apply propext
    constructor
    · apply least _ _ (closed S)
      rintro y (hy | rfl)
      · exact extensive S y hy
      · exact hb
    · exact least S _ (closed _) (fun y hy => extensive _ y (Or.inl hy)) x

#print axioms hull_insert_eq_iff
#print axioms characteristic_translation
#print axioms ternary_third_power
#print axioms stage_correspondence
#print axioms stage_counts
#print axioms full_hull
#print axioms projection_loses_direction
end SignalY.Manuscript.R130.HullGrowth
