import Audit
import SignalY.AffineSignedResidue
namespace SignalY.Audit.BoundedWitness
open SignalY.AffineSignedResidue

def bounded (h x : Int) : Prop := -h <= x /\ x <= h

def tokenBound (h : Int) : TreeToken -> Prop
  | .leaf d => bounded h d
  | .bundle _ => True

def projectToken (m : Int) : TreeToken -> TreeToken
  | .leaf d => .leaf (d % m)
  | .bundle n => .bundle n

def restoreToken (m h : Int) : TreeToken -> TreeToken
  | .leaf d => .leaf ((recover m h d).getD 0)
  | .bundle n => .bundle n

theorem token_roundtrip (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (t : TreeToken) (ht : tokenBound h t) :
    restoreToken m h (projectToken m t) = t := by
  cases t with
  | leaf d =>
    have hd : -h <= d /\ d <= h := ht
    simp [projectToken, restoreToken, recover_roundtrip m h d hh hm hd]
  | bundle n => rfl

theorem tokens_roundtrip (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (ts : List TreeToken) (ht : forall t, t ∈ ts -> tokenBound h t) :
    (ts.map (projectToken m)).map (restoreToken m h) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons]
    rw [token_roundtrip m h hh hm t (ht t (by simp))]
    rw [ih (fun x hx => ht x (by simp [hx]))]

structure Witness (h : Int) where
  a : Int
  r : Int
  tree : MovementTree
  ha : bounded h a
  hr : bounded h r
  ht : forall t, t ∈ encodeTree tree -> tokenBound h t

def project (m : Int) {h : Int} (w : Witness h) :
    Int × Int × List TreeToken :=
  (w.a % m, w.r % m, (encodeTree w.tree).map (projectToken m))

theorem project_injective (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (x y : Witness h) (e : project m x = project m y) : x = y := by
  have ea := bounded_unique m h x.a y.a hm x.ha y.ha (congrArg Prod.fst e)
  have er := bounded_unique m h x.r y.r hm x.hr y.hr (congrArg (fun z => z.2.1) e)
  have et := congrArg (fun z => z.2.2) e
  change (encodeTree x.tree).map (projectToken m) = (encodeTree y.tree).map (projectToken m) at et
  have ec := congrArg (List.map (restoreToken m h)) et
  rw [tokens_roundtrip m h hh hm _ x.ht, tokens_roundtrip m h hh hm _ y.ht] at ec
  have ed := congrArg decodeExact ec
  rw [tree_roundtrip, tree_roundtrip] at ed
  have ee := Option.some.inj ed
  cases x
  cases y
  simp_all

theorem locked_execution {h : Int} (w : Witness h) :
    treeReplay (w.a+w.r) w.tree - treeReplay w.a w.tree = w.r := by
  rw [tree_affine]
  omega

theorem composition_recovered (m h : Int) (hh : 0 <= h) (hm : 2*h < m)
    (r s : Witness h -> Witness h -> Prop) (a c : Witness h) :
    (Exists fun b => SignalY.Audit.Lift (project m) (project m) r (project m a) b /\
      SignalY.Audit.Lift (project m) (project m) s b (project m c)) <->
    Exists fun j => r a j /\ s j c :=
  (SignalY.Audit.universal (project m)).mp (project_injective m h hh hm) r s a c

#print axioms token_roundtrip
#print axioms tokens_roundtrip
#print axioms project_injective
#print axioms locked_execution
#print axioms composition_recovered
end SignalY.Audit.BoundedWitness
