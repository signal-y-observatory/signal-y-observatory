import SignalY
open SignalY.Recovery
namespace ExternalTetraScalar
 theorem scalar : forall (k a b : Fin 3) (i : Fin 4), tetra (k*a) (k*b) i = k * tetra a b i := by decide
 #print axioms scalar
end ExternalTetraScalar