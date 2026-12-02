import SignalY
open SignalY.Recovery
namespace ExternalTetra
 theorem additive : forall (a b c d : Fin 3) (i : Fin 4), tetra (a+c) (b+d) i = tetra a b i + tetra c d i := by decide
 def weight (a b : Fin 3) : Nat := (List.finRange 4).countP (fun i => tetra a b i != 0)
 theorem nonzero_weight : forall (a b : Fin 3), a != 0 || b != 0 -> weight a b = 3 := by decide
 theorem distance : forall (a b c d : Fin 3), a != c || b != d -> (List.finRange 4).countP (fun i => tetra a b i != tetra c d i) = 3 := by decide
 #print axioms additive
 #print axioms nonzero_weight
 #print axioms distance
end ExternalTetra