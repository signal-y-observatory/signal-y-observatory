import SignalY.ThreeLatticeSequence
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence
namespace GuardedHistory
inductive Path : Nat -> Nat -> Type
 | nil (n : Nat) : Path n n
 | step {m n : Nat} (k : Nat) : Path m (k+n) -> Path m n
def move {m n : Nat} (p : Path m n) : Word m -> Word n :=
 match p with
 | .nil _ => id
 | .step k prev => fun w => truncate _ k (move prev w)
def exactMove {m n : Nat} (p : Path m n) (s : Word m -> Prop) : Word n -> Prop :=
 match p with
 | .nil _ => s
 | .step k prev => Image _ k (exactMove prev s)
theorem recover {m n : Nat} (p : Path m n) (s : Word m -> Prop) (x : Word n) :
 exactMove p s x <-> Exists (fun w => s w /\ move p w = x) := by
 induction p with
 | nil =>
   constructor
   . intro h; exact ⟨x,h,rfl⟩
   . rintro ⟨w,hw,e⟩; change w = x at e; subst w; exact hw
 | step k prev ih =>
   constructor
   . rintro ⟨v,hv,e⟩
     obtain ⟨w,hw,ew⟩ := (ih v).mp hv
     exact ⟨w,hw,by change truncate _ k (move prev w) = x; rw [ew,e]⟩
   . rintro ⟨w,hw,e⟩
     exact ⟨move prev w,(ih _).mpr ⟨w,hw,rfl⟩,e⟩
def lockedMove {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
 (p : Path m n) (s : LockedState A B root m) : LockedState A B root n :=
 match p with
 | .nil _ => s
 | .step k prev => advance (k:=k) (lockedMove prev s)
theorem locked_history {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
 (p : Path m n) (s : LockedState A B root m) :
 (lockedMove p s).relation = root := (lockedMove p s).identity
#print axioms recover
#print axioms locked_history
end GuardedHistory