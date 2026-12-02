import SignalY.Coordinates
namespace SignalY.Audit.TernaryRule
open SignalY.Recovery
open Tracework.RecursiveGrowth

def zero (n : Nat) : Space n := fun _ => 0
def basis {n : Nat} (j : Fin n) : Space n := fun i => if i=j then 1 else 0
def sum3 : (n : Nat) → (Fin n → Fin 3) → Fin 3
  | 0, _ => 0
  | n+1, f => f 0 + sum3 n (fun i => f i.succ)

private theorem add_zero3 : ∀ a : Fin 3, a+0=a := by decide
private theorem zero_add3 : ∀ a : Fin 3, 0+a=a := by decide
private theorem mul_zero3 : ∀ a : Fin 3, a*0=0 := by decide
private theorem mul_one3 : ∀ a : Fin 3, a*1=a := by decide

theorem sum_zero (n : Nat) : sum3 n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (0 : Fin 3) + sum3 n (fun _ => 0) = 0
    rw [ih, add_zero3]

theorem sum_single (n : Nat) (j : Fin n) (v : Fin 3) :
    sum3 n (fun i => if i=j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [sum3, Fin.succ_ne_zero, sum_zero, add_zero3]
    · simp [sum3, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), ih, zero_add3]

structure Rule (n : Nat) where
  matrix : Fin n → Fin n → Fin 3
  translation : Space n

def eval {n : Nat} (p : Rule n) (x : Space n) : Space n :=
  fun i => sum3 n (fun j => p.matrix i j * x j) + p.translation i

theorem origin {n : Nat} (p : Rule n) (i : Fin n) :
    eval p (zero n) i = p.translation i := by
  simp [eval, zero, mul_zero3, sum_zero, zero_add3]

theorem column {n : Nat} (p : Rule n) (i j : Fin n) :
    eval p (basis j) i - eval p (zero n) i = p.matrix i j := by
  have e : (fun k => p.matrix i k * basis j k) = (fun k => if k=j then p.matrix i j else 0) := by
    funext k
    by_cases h : k=j
    · subst k; simp [basis, mul_one3]
    · simp [basis,h,mul_zero3]
  rw [origin]
  unfold eval
  rw [e, sum_single]
  exact (by decide : ∀ a b : Fin 3, a+b-b=a) _ _

theorem unique_rule {n : Nat} (p q : Rule n) (h : eval p = eval q) : p=q := by
  have ht : p.translation=q.translation := by
    funext i
    rw [← origin p i, ← origin q i,h]
  have hm : p.matrix=q.matrix := by
    funext i j
    rw [← column p i j, ← column q i j,h]
  cases p
  cases q
  simp_all

#print axioms origin
#print axioms column
#print axioms unique_rule
end SignalY.Audit.TernaryRule