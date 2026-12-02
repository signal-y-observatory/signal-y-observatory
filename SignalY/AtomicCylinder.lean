import SignalY.AtomicLattice
namespace SignalY.AtomicCylinder
open SignalY.Recovery SignalY.ElementCarrier SignalY.AtomicLattice SignalY.AffineProjection
 theorem atomic_residue (e : DomainStructure.Element) : encode 2 (truncate 2 3 (elementWord e)) = encode 5 (elementWord e) % 9 := by
  exact connected_parent 2 3 (elementWord e)
 theorem subset_refinement (s : DomainStructure.Element -> Prop) (p : Word 2) : Image 2 3 (Transport s) p <-> Exists (fun e => And (s e) (encode 5 (elementWord e) % 9 = encode 2 p)) := by
  constructor
  . rintro ⟨w,⟨e,he,hw⟩,hp⟩
    subst w
    exact ⟨e,he,(atomic_residue e).symm.trans (congrArg (encode 2) hp)⟩
  . rintro ⟨e,he,hr⟩
    refine ⟨elementWord e,⟨e,he,rfl⟩,?_⟩
    simpa only [recover] using congrArg (decode 2) ((atomic_residue e).trans hr)
end SignalY.AtomicCylinder