import SignalY.MovementComposition
namespace SignalY.ProjectionBoundary
open SignalY.Recovery SignalY.AffineProjection
 theorem distinct_children : decode 2 0 ≠ decode 2 3 := by
  intro h
  have e := congrArg (encode 2) h
  have h0 : encode 2 (decode 2 0) = 0 := by decide
  have h3 : encode 2 (decode 2 3) = 3 := by decide
  rw [h0,h3] at e
  omega
 theorem shared_parent : truncate 1 1 (decode 2 0) = truncate 1 1 (decode 2 3) := by
  rw [truncate_decode,truncate_decode]
  rfl
 theorem projection_not_meet : Exists (fun p : Word 1 => And (And (Image 1 1 (fun w => w = decode 2 0) p) (Image 1 1 (fun w => w = decode 2 3) p)) (Not (Image 1 1 (fun w => And (w = decode 2 0) (w = decode 2 3)) p))) := by
  refine ⟨truncate 1 1 (decode 2 0), ⟨⟨_,rfl,rfl⟩,⟨_,rfl,shared_parent.symm⟩⟩,?_⟩
  rintro ⟨w,h,_⟩
  exact distinct_children (h.1.symm.trans h.2)
end SignalY.ProjectionBoundary