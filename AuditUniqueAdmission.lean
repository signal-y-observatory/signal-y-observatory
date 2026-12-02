import AuditWitnessAdmission
namespace SignalY.Audit.WitnessAdmission
open SignalY.Audit.BoundedWitness
open SignalY.AffineSignedResidue

theorem admission_exists_iff (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (z : Int × Int × List TreeToken) :
    (∃ a r t, admitRaw m h z = some (a,r,t)) ↔
    (∃ w : Witness h, project m w = z) := by
  constructor
  · rintro ⟨a,r,t,e⟩
    obtain ⟨w,_,_,_,hw⟩ := admission_sound m h z a r t e
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨w.a,w.r,w.tree,hw ▸ admission_roundtrip m h hh hm w⟩

theorem admission_unique (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (z : Int × Int × List TreeToken) (a r : Int) (t : MovementTree)
    (e : admitRaw m h z = some (a,r,t)) :
    ∃ w : Witness h, project m w = z ∧
      w.a = a ∧ w.r = r ∧ w.tree = t ∧
      (∀ v : Witness h, project m v = z → v = w) := by
  obtain ⟨w,ha,hr,ht,hp⟩ := admission_sound m h z a r t e
  exact ⟨w,hp,ha,hr,ht,fun v hv => project_injective m h hh hm v w (hv.trans hp.symm)⟩

theorem rejection_iff (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (z : Int × Int × List TreeToken) :
    admitRaw m h z = none ↔ ¬ (∃ w : Witness h, project m w = z) := by
  constructor
  · intro hn he
    obtain ⟨a,r,t,e⟩ := (admission_exists_iff m h hh hm z).mpr he
    rw [hn] at e
    contradiction
  · intro hn
    cases e : admitRaw m h z with
    | none => rfl
    | some p =>
      obtain ⟨a,r,t⟩ := p
      exact False.elim (hn ((admission_exists_iff m h hh hm z).mp ⟨a,r,t,e⟩))

#print axioms admission_exists_iff
#print axioms admission_unique
#print axioms rejection_iff
end SignalY.Audit.WitnessAdmission