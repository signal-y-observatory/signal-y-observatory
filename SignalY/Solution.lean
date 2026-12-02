import SignalY.Spec
namespace SignalY.Solution
open SignalY.Recovery
 theorem recovery : Spec.Recovery := recover
 theorem projection : Spec.Projection := connected_parent
 theorem movement : Spec.Movement := affine_parent
 theorem tetracode : Spec.Tetracode := tetra_two_positions
 theorem elements : Spec.Elements := SignalY.ElementCarrier.relation_recover
end SignalY.Solution