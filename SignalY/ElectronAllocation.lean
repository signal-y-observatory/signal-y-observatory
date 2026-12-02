import SignalY.NestedPopulation
namespace SignalY.ElectronAllocation
 def allocate (e c : Nat) : Nat := min e c
 def remaining (e c : Nat) : Nat := e - allocate e c
 theorem bounded (e c : Nat) : allocate e c <= c := Nat.min_le_right _ _
 theorem conservation (e c : Nat) : allocate e c + remaining e c = e := by
  have h : allocate e c <= e := Nat.min_le_left _ _
  unfold remaining
  omega
 def fill (e : Nat) : List Nat -> List Nat
  | [] => []
  | c::cs => allocate e c :: fill (remaining e c) cs
 def leftover (e : Nat) : List Nat -> Nat
  | [] => e
  | c::cs => leftover (remaining e c) cs
 theorem recursive_conservation (e : Nat) (cs : List Nat) : (fill e cs).sum + leftover e cs = e := by
  induction cs generalizing e with
  | nil => simp [fill,leftover]
  | cons c cs ih =>
    simp only [fill,leftover,List.sum_cons]
    have h := ih (remaining e c)
    have h2 := conservation e c
    omega
 theorem shape (e : Nat) (cs : List Nat) : (fill e cs).length = cs.length := by
  induction cs generalizing e with
  | nil => rfl
  | cons c cs ih => simp [fill,ih]
end SignalY.ElectronAllocation