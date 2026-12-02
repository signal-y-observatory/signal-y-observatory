import SignalY.AtomicRelations
namespace SignalY.AtomicLattice
open SignalY.Recovery SignalY.ElementCarrier
 def Transport (s : DomainStructure.Element -> Prop) (w : Word 5) : Prop := Exists (fun e => And (s e) (elementWord e = w))
 theorem membership (s : DomainStructure.Element -> Prop) (e : DomainStructure.Element) : Transport s (elementWord e) <-> s e := by
  constructor
  . rintro ⟨a,ha,he⟩
    exact element_injective a e he ▸ ha
  . intro h; exact ⟨e,h,rfl⟩
 theorem union_transport (s t : DomainStructure.Element -> Prop) (w : Word 5) : Transport (fun e => Or (s e) (t e)) w <-> Or (Transport s w) (Transport t w) := by
  constructor
  . rintro ⟨e,h,he⟩; cases h with
    | inl hs => exact Or.inl ⟨e,hs,he⟩
    | inr ht => exact Or.inr ⟨e,ht,he⟩
  . intro h; cases h with
    | inl hs => obtain ⟨e,he,hw⟩ := hs; exact ⟨e,Or.inl he,hw⟩
    | inr ht => obtain ⟨e,he,hw⟩ := ht; exact ⟨e,Or.inr he,hw⟩
 theorem meet_transport (s t : DomainStructure.Element -> Prop) (w : Word 5) : Transport (fun e => And (s e) (t e)) w <-> And (Transport s w) (Transport t w) := by
  constructor
  . rintro ⟨e,h,he⟩; exact ⟨⟨e,h.1,he⟩,⟨e,h.2,he⟩⟩
  . rintro ⟨⟨a,ha,haw⟩,⟨b,hb,hbw⟩⟩
    have h := element_injective a b (haw.trans hbw.symm)
    exact ⟨a,⟨ha,h.symm ▸ hb⟩,haw⟩
end SignalY.AtomicLattice