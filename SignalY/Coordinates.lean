import SignalY.Recovery
namespace Tracework.RecursiveGrowth
 abbrev Space (n : Nat) := Fin n → Fin 3
 def project {n m : Nat} (h : n ≤ m) (x : Space m) : Space n := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
 def third {n : Nat} (x y : Space n) : Space n := fun i => x i + x i - y i
 theorem compose {n m k : Nat} (h : n ≤ m) (g : m ≤ k) (x : Space k) : project h (project g x) = project (Nat.le_trans h g) x := rfl
 theorem affine {n m : Nat} (h : n ≤ m) (x y : Space m) : project h (third x y) = third (project h x) (project h y) := rfl
 def observe {n : Nat} (x : Space n) (i j : Fin n) (d : Fin 3) := x i + d * x j
 theorem observation {n m : Nat} (h : n ≤ m) (x : Space m) (i j : Fin n) (d : Fin 3) : observe (project h x) i j d = observe x ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩ ⟨j.val,Nat.lt_of_lt_of_le j.isLt h⟩ d := rfl
 def lift {n m : Nat} (h : n ≤ m) (s : Space n → Prop) := fun x => s (project h x)
 theorem alternatives {n m : Nat} (h : n ≤ m) (s t : Space n → Prop) (x : Space m) : lift h (fun y => s y ∨ t y) x ↔ lift h s x ∨ lift h t x := Iff.rfl
end Tracework.RecursiveGrowth
namespace SignalY.Recovery
open Tracework.RecursiveGrowth
 def coords : (n : Nat) → Word n → Space n
 | 0, _, i => Fin.elim0 i
 | n+1, w, i => Fin.cases w.1 (coords n w.2) i
 def word : (n : Nat) → Space n → Word n
 | 0, _ => ()
 | n+1, x => (x 0, word n (fun i => x i.succ))
 theorem word_coords : ∀ n (w : Word n), word n (coords n w) = w := by
   intro n
   induction n with
   | zero => intro w; cases w; rfl
   | succ n ih =>
     intro w
     rcases w with ⟨d,w⟩
     change (d, word n (coords n w)) = (d,w)
     exact congrArg (fun v : Word n => (d,v)) (ih w)
 theorem coords_word : ∀ n (x : Space n), coords n (word n x) = x := by
   intro n
   induction n with
   | zero => intro x; funext i; exact Fin.elim0 i
   | succ n ih =>
     intro x
     funext i
     refine Fin.cases ?_ (fun j => ?_) i
     · rfl
     · exact congrFun (ih (fun j => x j.succ)) j
 def wordThird {n : Nat} (x y : Word n) : Word n := word n (third (coords n x) (coords n y))
 theorem affine_transport {n : Nat} (x y : Word n) : coords n (wordThird x y) = third (coords n x) (coords n y) := coords_word _ _
end SignalY.Recovery
