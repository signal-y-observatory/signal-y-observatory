import SignalY.CarrierRelation
namespace SignalY.RelationBoundary
open SignalY.Recovery SignalY.CarrierRelation
 def f (_ : Unit) : Word 0 := ()
 def g (_ : Bool) : Word 0 := ()
 def r : Tracework.Rel Unit Bool := fun _ b => b = false
 def s : Tracework.Rel Bool Unit := fun b _ => b = true
 theorem original_empty : Not (Tracework.comp r s () ()) := by
  rintro ⟨b,h1,h2⟩
  change b = false at h1
  change b = true at h2
  cases h1.symm.trans h2
 theorem false_connection : Tracework.comp (Transport f g r) (Transport g f s) () () := by
  exact ⟨(),⟨(),false,rfl,rfl,rfl⟩,⟨true,(),rfl,rfl,rfl⟩⟩
 theorem transport_empty : Not (Transport f f (Tracework.comp r s) () ()) := by
  rintro ⟨a,b,h,_,_⟩
  cases a
  cases b
  exact original_empty h
end SignalY.RelationBoundary