import AuditBoundedTreeWitness
import AuditDecoderSoundness
namespace SignalY.Audit.WitnessAdmission
open SignalY.AffineSignedResidue
open SignalY.Audit.BoundedWitness SignalY.Audit.DecoderSoundness

def checkedTokens (m h : Int) : List TreeToken -> Option (List TreeToken)
  | [] => some []
  | t::ts => do
    let u <- checkedToken m h t
    let us <- checkedTokens m h ts
    pure (u::us)

theorem checked_tokens_roundtrip (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (ts : List TreeToken) (ht : forall t, t ∈ ts -> tokenBound h t) :
    checkedTokens m h (ts.map (projectToken m)) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have head : checkedToken m h (projectToken m t) = some t := by
      cases t with
      | leaf d => exact checked_token_roundtrip m h d hh hm (ht (.leaf d) (by simp))
      | bundle n => rfl
    simp [checkedTokens, head, ih (fun x hx => ht x (by simp [hx]))]

def admitRaw (m h : Int) (z : Int × Int × List TreeToken) :
    Option (Int × Int × MovementTree) := do
  let a <- recover m h z.1
  let r <- recover m h z.2.1
  let ts <- checkedTokens m h z.2.2
  let t <- checkedExact ts
  pure (a,r,t)

theorem admission_roundtrip (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (w : Witness h) :
    admitRaw m h (project m w) = some (w.a,w.r,w.tree) := by
  simp [admitRaw, project, recover_roundtrip m h w.a hh hm w.ha,
    recover_roundtrip m h w.r hh hm w.hr,
    checked_tokens_roundtrip m h hh hm _ w.ht, checked_exact_roundtrip]

theorem checked_tokens_sound (m h : Int) (xs ys : List TreeToken)
    (e : checkedTokens m h xs = some ys) :
    ys.map (projectToken m) = xs ∧ (forall t, t ∈ ys -> tokenBound h t) := by
  induction xs generalizing ys with
  | nil =>
    have he : [] = ys := Option.some.inj e
    subst ys
    simp
  | cons x xs ih =>
    cases hx : checkedToken m h x with
    | none => simp [checkedTokens, hx] at e
    | some y =>
      cases hs : checkedTokens m h xs with
      | none => simp [checkedTokens, hx, hs] at e
      | some zs =>
        have he : y::zs = ys := by simpa [checkedTokens, hx, hs] using e
        subst ys
        have hy : projectToken m y = x ∧ tokenBound h y := by
          cases x with
          | bundle n =>
            have eq : TreeToken.bundle n = y := Option.some.inj hx
            subst y
            exact ⟨rfl, trivial⟩
          | leaf d =>
            cases hd : recover m h d with
            | none => simp [checkedToken, hd] at hx
            | some v =>
              have eq : TreeToken.leaf v = y := by simpa [checkedToken, hd] using hx
              subst y
              have hv := recover_sound m h d v hd
              exact ⟨congrArg TreeToken.leaf hv.2.2.2.2, ⟨hv.2.2.1,hv.2.2.2.1⟩⟩
        have tail := ih zs hs
        constructor
        · simp [hy.1, tail.1]
        · intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with he | he
          · subst t; exact hy.2
          · exact tail.2 t he

theorem admission_sound (m h : Int) (z : Int × Int × List TreeToken)
    (a r : Int) (t : MovementTree)
    (e : admitRaw m h z = some (a,r,t)) :
    ∃ w : Witness h, w.a = a ∧ w.r = r ∧ w.tree = t ∧ project m w = z := by
  rcases z with ⟨x,y,xs⟩
  cases ha : recover m h x with
  | none => simp [admitRaw, ha] at e
  | some aa =>
    cases hr : recover m h y with
    | none => simp [admitRaw, ha, hr] at e
    | some rr =>
      cases hs : checkedTokens m h xs with
      | none => simp [admitRaw, ha, hr, hs] at e
      | some ts =>
        cases ht : checkedExact ts with
        | none => simp [admitRaw, ha, hr, hs, ht] at e
        | some tt =>
          have he : (aa,rr,tt) = (a,r,t) := by simpa [admitRaw, ha, hr, hs, ht] using e
          cases he
          have ba := recover_sound m h x a ha
          have br := recover_sound m h y r hr
          have bt := checked_tokens_sound m h xs ts hs
          have ec := checked_exact_sound ts t ht
          refine ⟨⟨a,r,t,⟨ba.2.2.1,ba.2.2.2.1⟩,⟨br.2.2.1,br.2.2.2.1⟩,?_⟩,rfl,rfl,rfl,?_⟩
          · rw [ec]; exact bt.2
          · simp [project, ba.2.2.2.2, br.2.2.2.2, ec, bt.1]

#print axioms admission_roundtrip
#print axioms checked_tokens_sound
#print axioms admission_sound
end SignalY.Audit.WitnessAdmission