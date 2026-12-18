namespace SignalY.ProofView.Chapter8Sphere

open SignalY.PhysicsLoopTransport

def startVec : Vec := (0,1,0)
def atY : Vec := xy.move startVec
def atZ : Vec := yz.move atY
def backAtX : Vec := zx.move atZ

theorem forward_edges :
    atY = (-1,0,0) ∧ atZ = (-1,0,0) ∧ backAtX = (0,0,1) := by
  norm_num [atY, atZ, backAtX, startVec, xy, yz, zx]

theorem reverse_edges :
    zx.move.symm backAtX = atZ ∧ yz.move.symm atZ = atY ∧
    xy.move.symm atY = startVec :=
  ⟨zx.move.symm_apply_apply atZ, yz.move.symm_apply_apply atY, xy.move.symm_apply_apply startVec⟩

theorem all_sites_tangent_unit :
    (dot (base .x) startVec = 0 ∧ dot startVec startVec = 1) ∧
    (dot (base .y) atY = 0 ∧ dot atY atY = 1) ∧
    (dot (base .z) atZ = 0 ∧ dot atZ atZ = 1) ∧
    (dot (base .x) backAtX = 0 ∧ dot backAtX backAtX = 1) := by
  norm_num [base, startVec, forward_edges.1, forward_edges.2.1, forward_edges.2.2, dot]

theorem same_site_different_vector :
    triangle.forward (base .x) = base .x ∧
      triangle.forward startVec = backAtX ∧ backAtX ≠ startVec := by
  exact ⟨triangle.base_forward, rfl, triangle_changes_tangent.2.1⟩

theorem reverse_recovers : triangle.backward backAtX = startVec :=
  triangle.backward_forward startVec

end SignalY.ProofView.Chapter8Sphere

#print axioms SignalY.ProofView.Chapter8Sphere.forward_edges
#print axioms SignalY.ProofView.Chapter8Sphere.reverse_edges
#print axioms SignalY.ProofView.Chapter8Sphere.all_sites_tangent_unit
#print axioms SignalY.ProofView.Chapter8Sphere.same_site_different_vector
#print axioms SignalY.ProofView.Chapter8Sphere.reverse_recovers
#eval "SY_CH8_SPHERE_LIVE_OK"
