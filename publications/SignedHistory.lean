import SignalYExternal.Proof008
open SignalY.Recovery
namespace SignedCarrier
def zig (z : Int) : Nat := if z < 0 then 2*z.natAbs-1 else 2*z.natAbs
theorem zig_injective (a b : Int) (h : zig a = zig b) : a = b := by
 unfold zig at h
 split at h <;> split at h <;> omega
theorem faithful_word (n : Nat) (a b : Int) (ha : zig a < 3^n) (hb : zig b < 3^n)
 (h : decode n (zig a) = decode n (zig b)) : a = b := by
 apply zig_injective
 have e := congrArg (encode n) h
 rw [reconstruct n _ ha, reconstruct n _ hb] at e
 exact e
theorem recover_word (n : Nat) (a : Int) (ha : zig a < 3^n) :
 encode n (decode n (zig a)) = zig a := reconstruct n _ ha
#print axioms zig_injective
#print axioms faithful_word
#print axioms recover_word
end SignedCarrier
namespace SignedCarrier
theorem capacity (v : Nat) : v < 3^(v+1) := by
 induction v with
 | zero => decide
 | succ v ih =>
   rw [Nat.pow_succ]
   omega
theorem adaptive (a : Int) : Exists (fun n => encode n (decode n (zig a)) = zig a) :=
 ⟨zig a+1, recover_word _ _ (capacity _)⟩
theorem cross_width (n m : Nat) (a b : Int) (ha : zig a < 3^n) (hb : zig b < 3^m)
 (h : encode n (decode n (zig a)) = encode m (decode m (zig b))) : a = b := by
 rw [recover_word n a ha, recover_word m b hb] at h
 exact zig_injective a b h
#print axioms capacity
#print axioms adaptive
#print axioms cross_width
end SignedCarrier
namespace SignedCarrier
open SignalY.CarrierCompression
def width (a : Int) := minimalWidth (zig a)
def packed (a : Int) := decode (width a) (zig a)
theorem packed_recover (a : Int) : encode (width a) (packed a) = zig a :=
 recover_word _ _ (compressed_bound _)
theorem packed_faithful (a b : Int)
 (h : encode (width a) (packed a) = encode (width b) (packed b)) : a = b := by
 rw [packed_recover, packed_recover] at h
 exact zig_injective _ _ h
theorem signed_history (a : Int × Int) (k : Nat) :
 encode (width ((ExternalAudit008.copies a k).1 + (ExternalAudit008.copies a k).2))
 (packed ((ExternalAudit008.copies a k).1 + (ExternalAudit008.copies a k).2)) =
 zig ((a.1+a.2)^k) := by
 rw [packed_recover, ExternalAudit008.total]
#print axioms packed_recover
#print axioms packed_faithful
#print axioms signed_history
end SignedCarrier
namespace SignedCarrier
def stored (a : Int) := encode (width a) (packed a)
theorem complete_history (a : Int × Int) (k : Nat) :
 stored ((ExternalAudit008.copies a k).1 + (ExternalAudit008.copies a k).2) = zig ((a.1+a.2)^k) /\
 stored ((ExternalAudit008.copies a k).1 - (ExternalAudit008.copies a k).2) = zig ((a.1-a.2)^k) /\
 stored (2*(ExternalAudit008.copies a k).2) = zig ((a.1+a.2)^k-(a.1-a.2)^k) := by
 simp only [stored, packed_recover, ExternalAudit008.total, ExternalAudit008.balance, ExternalAudit008.negative_count, and_self]
theorem pair_recover (a b : Int × Int)
 (ht : stored (a.1+a.2) = stored (b.1+b.2))
 (hb : stored (a.1-a.2) = stored (b.1-b.2)) : a = b := by
 have t := packed_faithful _ _ ht
 have d := packed_faithful _ _ hb
 apply Prod.ext <;> omega
#print axioms complete_history
#print axioms pair_recover
end SignedCarrier
namespace SignedCarrier
open SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence
def exactSigned (n : Nat) (a : Int) (w : Word n) : Prop := w = decode n (zig a)
theorem signed_membership (n k : Nat) (a : Int) (h : zig a < 3^(k+n)) (p : Word n) :
 (residueStage n k (exactSigned (k+n) a) (encode n p) /\ Image n k (exactSigned (k+n) a) p) <->
 p = truncate n k (decode (k+n) (zig a)) := by
 constructor
 . rintro ⟨_,w,hw,e⟩
   exact e.symm.trans (congrArg (truncate n k) hw)
 . intro e
   have hi : Image n k (exactSigned (k+n) a) p := ⟨decode (k+n) (zig a),rfl,e.symm⟩
   exact ⟨(cycle n k _ p).2.mpr (extensive _ _ hi),hi⟩
theorem signed_source_unique (n : Nat) (a b : Int) (ha : zig a < 3^n) (hb : zig b < 3^n)
 (w : Word n) (h1 : exactSigned n a w) (h2 : exactSigned n b w) : a = b :=
 faithful_word n a b ha hb (h1.symm.trans h2)
#print axioms signed_membership
#print axioms signed_source_unique
end SignedCarrier
namespace SignedCarrier
open SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence
def triple (a : Int × Int) (j : Nat) : Fin 3 -> Int :=
 fun i => if i = 0 then (ExternalAudit008.copies a j).1 + (ExternalAudit008.copies a j).2
 else if i = 1 then (ExternalAudit008.copies a j).1 - (ExternalAudit008.copies a j).2
 else 2*(ExternalAudit008.copies a j).2
def tripleCarrier (n : Nat) (a : Int × Int) (j : Nat) (w : Word n) : Prop :=
 Exists (fun i : Fin 3 => exactSigned n (triple a j i) w)
theorem triple_move (n k : Nat) (a : Int × Int) (j : Nat) (p : Word n) :
 (residueStage n k (tripleCarrier (k+n) a j) (encode n p) /\ Image n k (tripleCarrier (k+n) a j) p) <->
 Exists (fun i : Fin 3 => p = truncate n k (decode (k+n) (zig (triple a j i)))) := by
 constructor
 . rintro ⟨_,w,⟨i,hi⟩,e⟩
   exact ⟨i,e.symm.trans (congrArg (truncate n k) hi)⟩
 . rintro ⟨i,e⟩
   have hi : Image n k (tripleCarrier (k+n) a j) p := ⟨_,⟨i,rfl⟩,e.symm⟩
   exact ⟨(cycle n k _ p).2.mpr (extensive _ _ hi),hi⟩
theorem triple_relation (a : Int × Int) (j : Nat) :
 triple a j 2 = triple a j 0 - triple a j 1 := by
 simp [triple]
 omega
#print axioms triple_move
#print axioms triple_relation
end SignedCarrier
namespace SignedCarrier
open SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence
def roleRoot (a : Int × Int) (j : Nat) : Tracework.Rel (Fin 3) Int :=
 fun i z => z = triple a j i
def roleState (n : Nat) (a : Int × Int) (j : Nat) :
 LockedState (Fin 3) Int (roleRoot a j) n :=
 ⟨roleRoot a j,rfl,tripleCarrier n a j⟩
theorem role_locked (n k : Nat) (a : Int × Int) (j : Nat) (i : Fin 3) (z : Int) :
 (advance (k:=k) (roleState (k+n) a j)).relation i z <-> z = triple a j i := by
 rw [(advance (k:=k) (roleState (k+n) a j)).identity]
 rfl
theorem role_destination (n k : Nat) (a : Int × Int) (j : Nat) (i : Fin 3) (z : Int)
 (h : (advance (k:=k) (roleState (k+n) a j)).relation i z) :
 Image n k (tripleCarrier (k+n) a j) (truncate n k (decode (k+n) (zig z))) := by
 rw [(role_locked n k a j i z).mp h]
 exact ⟨_,⟨i,rfl⟩,rfl⟩
#print axioms role_locked
#print axioms role_destination
end SignedCarrier
namespace SignedCarrier
theorem role_transition (a : Int × Int) (j : Nat) :
 triple a (j+1) 0 = triple a j 0 * (a.1+a.2) /\
 triple a (j+1) 1 = triple a j 1 * (a.1-a.2) /\
 triple a (j+1) 2 = triple a j 0 * (a.1+a.2) - triple a j 1 * (a.1-a.2) := by
 have t := ExternalAudit008.total a j
 have d := ExternalAudit008.balance a j
 have t' := ExternalAudit008.total a (j+1)
 have d' := ExternalAudit008.balance a (j+1)
 have r := triple_relation a (j+1)
 have ht : triple a (j+1) 0 = triple a j 0 * (a.1+a.2) := by
   simp [triple]
   rw [t',t,Int.pow_succ]
 have hd : triple a (j+1) 1 = triple a j 1 * (a.1-a.2) := by
   simp [triple]
   rw [d',d,Int.pow_succ]
 exact ⟨ht,hd,by rw [r,ht,hd]⟩
#print axioms role_transition
end SignedCarrier
namespace SignedCarrier
def replayRoles (a : Int × Int) : Nat -> Int × Int
 | 0 => (1,1)
 | j+1 => ((replayRoles a j).1*(a.1+a.2),(replayRoles a j).2*(a.1-a.2))
theorem replay_history (a : Int × Int) (j : Nat) :
 (replayRoles a j).1 = triple a j 0 /\
 (replayRoles a j).2 = triple a j 1 := by
 induction j with
 | zero => simp [replayRoles,triple,ExternalAudit008.copies]
 | succ j ih =>
   have h := role_transition a j
   exact ⟨by rw [replayRoles,ih.1,h.1],by rw [replayRoles,ih.2,h.2.1]⟩
theorem replay_third (a : Int × Int) (j : Nat) :
 (replayRoles a j).1 - (replayRoles a j).2 = triple a j 2 := by
 rw [(replay_history a j).1,(replay_history a j).2,triple_relation]
#print axioms replay_history
#print axioms replay_third
end SignedCarrier