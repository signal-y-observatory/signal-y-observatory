import AuditMachineReverse
namespace SignalY.Audit.RetainedContract
open SignalY.AffineSignedResidue
open SignalY.Audit.BoundedWitness
open SignalY.Audit.WitnessAdmission
open SignalY.Audit.MachineBoundary

theorem retained_contract (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (hM : fits m) (w : Witness h)
    (hpA : prefixFits w.a (flatten w.tree))
    (hpB : prefixFits (w.a+w.r) (flatten w.tree)) :
    admitRaw m h (project m w) = some (w.a,w.r,w.tree) ∧
    checkedReplay w.a (flatten w.tree) = some (treeReplay w.a w.tree) ∧
    checkedReplay (w.a+w.r) (flatten w.tree) = some (treeReplay (w.a+w.r) w.tree) ∧
    checkedRewind (treeReplay w.a w.tree) (flatten w.tree) = some w.a ∧
    checkedRewind (treeReplay (w.a+w.r) w.tree) (flatten w.tree) = some (w.a+w.r) ∧
    treeReplay (w.a+w.r) w.tree - treeReplay w.a w.tree = w.r ∧
    (∀ v : Witness h, project m v = project m w → v = w) := by
  have ha : fits w.a := recovery_fits m h _ _ hM
    (recover_roundtrip m h w.a hh hm w.ha)
  have hb := initial_pair_fits m h w.a w.r hM hm w.ha w.hr
  have ea : checkedReplay w.a (flatten w.tree) = some (treeReplay w.a w.tree) :=
    replay_exact _ _ hpA
  have eb : checkedReplay (w.a+w.r) (flatten w.tree) = some (treeReplay (w.a+w.r) w.tree) :=
    replay_exact _ _ hpB
  exact ⟨admission_roundtrip m h hh hm w, ea, eb,
    checked_reverse_roundtrip _ _ _ ha ea,
    checked_reverse_roundtrip _ _ _ hb eb,
    locked_execution w,
    fun v hv => project_injective m h hh hm v w hv⟩

#print axioms retained_contract
end SignalY.Audit.RetainedContract