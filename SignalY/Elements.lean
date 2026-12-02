import SignalY.Tetracode
import SignalY.Domain
namespace SignalY.ElementCarrier
open SignalY.Recovery
 def slotWord (e : Fin 119) : Word 5 := decode 5 e.val
 theorem slot_recover (e : Fin 119) : encode 5 (slotWord e) = e.val := reconstruct 5 e.val (by have h := e.isLt; omega)
 theorem slot_injective (a b : Fin 119) (h : slotWord a = slotWord b) : a = b := by
   apply Fin.ext
   exact (slot_recover a).symm.trans ((congrArg (encode 5) h).trans (slot_recover b))
 def elementWord (e : DomainStructure.Element) : Word 5 := slotWord (DomainStructure.embed e)
 theorem element_injective (a b : DomainStructure.Element) (h : elementWord a = elementWord b) : a = b := DomainStructure.embed_unique a b (slot_injective _ _ h)
 theorem relation_recover (a b : DomainStructure.Relation DomainStructure.Element) (h : a.map elementWord = b.map elementWord) : a = b := DomainStructure.map_injective elementWord element_injective a b h
 theorem element_atomic (e : DomainStructure.Element) : encode 5 (elementWord e) + 1 = DomainStructure.atomicNumber e := by
   exact congrArg (fun x => x+1) (slot_recover (DomainStructure.embed e))
end SignalY.ElementCarrier
