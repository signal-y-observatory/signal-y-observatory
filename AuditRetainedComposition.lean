import AuditRetainedContract
namespace SignalY.Audit.RetainedContract
open SignalY.AffineSignedResidue
open SignalY.Audit.BoundedWitness
open SignalY.Audit.WitnessAdmission
open SignalY.Audit.MachineBoundary

theorem retained_composition_contract (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (hM : fits m) (w : Witness h)
    (hpA : prefixFits w.a (flatten w.tree))
    (hpB : prefixFits (w.a+w.r) (flatten w.tree)) :
    (admitRaw m h (project m w) = some (w.a,w.r,w.tree) ∧
    checkedReplay w.a (flatten w.tree) = some (treeReplay w.a w.tree) ∧
    checkedReplay (w.a+w.r) (flatten w.tree) = some (treeReplay (w.a+w.r) w.tree) ∧
    checkedRewind (treeReplay w.a w.tree) (flatten w.tree) = some w.a ∧
    checkedRewind (treeReplay (w.a+w.r) w.tree) (flatten w.tree) = some (w.a+w.r) ∧
    treeReplay (w.a+w.r) w.tree - treeReplay w.a w.tree = w.r ∧
    (∀ v : Witness h, project m v = project m w → v = w)) ∧
    (∀ (r s : Witness h → Witness h → Prop) (a c : Witness h),
      (∃ b, SignalY.Audit.Lift (project m) (project m) r (project m a) b ∧
        SignalY.Audit.Lift (project m) (project m) s b (project m c)) ↔
      ∃ j, r a j ∧ s j c) :=
  ⟨retained_contract m h hh hm hM w hpA hpB,
    fun r s a c => composition_recovered m h hh hm r s a c⟩

#print axioms retained_composition_contract
end SignalY.Audit.RetainedContract