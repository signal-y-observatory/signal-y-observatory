import SignalY.Elements
namespace SignalY.Spec
open SignalY.Recovery
def Recovery : Prop := forall n (w : Word n), decode n (encode n w) = w
def Projection : Prop := forall n k (w : Word (k+n)), encode n (truncate n k w) = encode (k+n) w % 3^n
def Movement : Prop := forall n k (x y : Word (k+n)), truncate n k (wordThird x y) = wordThird (truncate n k x) (truncate n k y)
def Tetracode : Prop := forall (a b c d : Fin 3) (i j : Fin 4), i ≠ j -> tetra a b i = tetra c d i -> tetra a b j = tetra c d j -> a = c ∧ b = d
def Elements : Prop := forall (a b : DomainStructure.Relation DomainStructure.Element), a.map SignalY.ElementCarrier.elementWord = b.map SignalY.ElementCarrier.elementWord -> a = b
end SignalY.Spec