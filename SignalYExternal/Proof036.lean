import SignalY
namespace ExternalAudit017
open SignalY.Recovery
 def index (base : Nat) (a b : Nat) := a + base*b
 theorem split (base a b : Nat) (h : a < base) : index base a b % base = a := by
  simp [index, Nat.add_mod, Nat.mod_eq_of_lt h]
 theorem faithful (base a b c d : Nat) (ha : a < base) (hc : c < base) (h : index base a b = index base c d) : a = c /\ b = d := by
  have e := congrArg (fun x => x % base) h
  rw [split base a b ha,split base c d hc] at e
  subst c
  have hp : 0 < base := by omega
  have em : base*b = base*d := by simpa [index] using h
  exact And.intro rfl (Nat.eq_of_mul_eq_mul_left hp em)
 def nested (base : Nat) : List Nat -> Nat
 | [] => 0
 | a::xs => index base a (nested base xs)
 theorem nestedFaithful (base : Nat) (xs ys : List Nat) (hl : xs.length = ys.length) (hx : forall a, a ∈ xs -> a < base) (hy : forall a, a ∈ ys -> a < base) (he : nested base xs = nested base ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have e := faithful base x (nested base xs) y (nested base ys) (hx x (by simp)) (hy y (by simp)) he
      obtain ⟨h1,h2⟩ := e
      have h3 := ih ys (by simpa using hl) (fun a ha => hx a (by simp [ha])) (fun a ha => hy a (by simp [ha])) h2
      rw [h1,h3]
 theorem carrierFaithful (base n : Nat) (xs ys : List Nat) (hl : xs.length = ys.length) (hx : forall a, a ∈ xs -> a < base) (hy : forall a, a ∈ ys -> a < base) (bx : nested base xs < 3^n) (byy : nested base ys < 3^n) (he : decode n (nested base xs) = decode n (nested base ys)) : xs = ys := by
  have e := congrArg (encode n) he
  rw [reconstruct n _ bx, reconstruct n _ byy] at e
  exact nestedFaithful base xs ys hl hx hy e
 theorem capacity (base : Nat) (xs : List Nat) (hb : base <= 9) (hx : forall a, a ∈ xs -> a < base) : nested base xs < 9^xs.length := by
  induction xs with
  | nil => simp [nested]
  | cons a xs ih =>
    have ha := hx a (by simp)
    have ht := ih (fun x h => hx x (by simp [h]))
    have hm := Nat.mul_le_mul_right (nested base xs) hb
    simp only [nested,index,List.length_cons,Nat.pow_succ]
    omega
 theorem autoFaithful (base : Nat) (xs ys : List Nat) (hb : base <= 9) (hl : xs.length = ys.length) (hx : forall a, a ∈ xs -> a < base) (hy : forall a, a ∈ ys -> a < base) (he : decode (2*xs.length) (nested base xs) = decode (2*xs.length) (nested base ys)) : xs = ys := by
  have bx := capacity base xs hb hx
  have byy := capacity base ys hb hy
  rw [← hl] at byy
  have eq : 3^(2*xs.length) = 9^xs.length := by rw [Nat.pow_mul]
  exact carrierFaithful base _ xs ys hl hx hy (by rw [eq]; exact bx) (by rw [eq]; exact byy) he
 def evaluate (f : List Nat -> Bool) (q : List Nat) := f q
 theorem auditBinding (base : Nat) (xs ys : List Nat) (f : List Nat -> Bool) (hb : base <= 9) (hl : xs.length = ys.length) (hx : forall a, a ∈ xs -> a < base) (hy : forall a, a ∈ ys -> a < base) (he : decode (2*xs.length) (nested base xs) = decode (2*xs.length) (nested base ys)) : xs = ys ∧ evaluate f xs = evaluate f ys := by
  have h := autoFaithful base xs ys hb hl hx hy he
  exact ⟨h, congrArg (evaluate f) h⟩
 def square : List (List Nat) := [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8]]
 def pentagram : List (List Nat) := [[0,1,2,6],[0,4,5,7],[3,1,5,8],[3,4,2,9],[6,7,8,9]]
 def localResponse (cs : List (List Nat)) (a i : Nat) : Bool :=
  match i with
  | 0 => false
  | j+1 => (cs[j]?.getD []).foldl (fun b v => b != a.testBit v) (j+1 == cs.length)
 def actualResponse (cs : List (List Nat)) : List Nat -> List Nat -> Bool
 | a::as, i::is => localResponse cs a i != actualResponse cs as is
 | _, _ => false
 theorem actualBinding (cs : List (List Nat)) (as xs ys : List Nat) (hb : cs.length+1 <= 9) (hl : xs.length = ys.length) (hx : forall a, a ∈ xs -> a < cs.length+1) (hy : forall a, a ∈ ys -> a < cs.length+1) (he : decode (2*xs.length) (nested (cs.length+1) xs) = decode (2*xs.length) (nested (cs.length+1) ys)) : xs = ys ∧ actualResponse cs as xs = actualResponse cs as ys := auditBinding (cs.length+1) xs ys (actualResponse cs as) hb hl hx hy he
 theorem squareIdentity : localResponse square 0 6 = true := by decide
 theorem pentagramIdentity : localResponse pentagram 0 5 = true := by decide
 def indexedResponses (cs : List (List Nat)) : List Nat -> List (List Nat × Bool)
 | [] => [([],false)]
 | a::as => (List.range (cs.length+1)).flatMap (fun i => (indexedResponses cs as).map (fun (q,v) => (i::q,localResponse cs a i != v)))
 theorem entryCorrect (cs : List (List Nat)) (as : List Nat) (q : List Nat) (v : Bool) (h : (q,v) ∈ indexedResponses cs as) : q.length = as.length ∧ actualResponse cs as q = v := by
  induction as generalizing q v with
  | nil => simp [indexedResponses] at h; obtain ⟨rfl,rfl⟩ := h; simp [actualResponse]
  | cons a as ih =>
    simp only [indexedResponses,List.mem_flatMap,List.mem_map] at h
    obtain ⟨i,hi,p,hp,he⟩ := h
    rcases p with ⟨r,w⟩
    have e := ih r w hp
    cases he
    simp [actualResponse,e.1,e.2]
 theorem complete (cs : List (List Nat)) (as q : List Nat) (hl : q.length = as.length) (hq : forall i, i ∈ q -> i < cs.length+1) : (q,actualResponse cs as q) ∈ indexedResponses cs as := by
  induction as generalizing q with
  | nil => cases q with
    | nil => simp [actualResponse,indexedResponses]
    | cons i q => simp at hl
  | cons a as ih =>
    cases q with
    | nil => simp at hl
    | cons i q =>
      have ht := ih q (by simpa using hl) (fun j hj => hq j (by simp [hj]))
      simp only [indexedResponses,List.mem_flatMap,List.mem_map]
      exact ⟨i,List.mem_range.mpr (hq i (by simp)),(q,actualResponse cs as q),ht,rfl⟩
 theorem branchUnique (cs : List (List Nat)) (a : Nat) (rs : List (List Nat × Bool)) (is : List Nat) (hr : rs.Pairwise (fun x y => x.1 ≠ y.1)) (hi : is.Nodup) : (is.flatMap (fun i => rs.map (fun (q,v) => (i::q,localResponse cs a i != v)))).Pairwise (fun x y => x.1 ≠ y.1) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hi
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨?_,ih ht,?_⟩
    · rw [List.pairwise_map]
      exact hr.imp (fun h e => h (List.cons.inj e).2)
    · intro x hx y hy e
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hy
      exact hn ((List.cons.inj e).1 ▸ hj)
 theorem unique (cs : List (List Nat)) (as : List Nat) : (indexedResponses cs as).Pairwise (fun x y => x.1 ≠ y.1) := by
  induction as with
  | nil => simp [indexedResponses]
  | cons a as ih => exact branchUnique cs a _ _ ih List.nodup_range
 def count (xs : List Bool) : Nat := (xs.filter id).length
 def combine (xs ys : List Bool) : List Bool := xs.flatMap (fun x => ys.map (fun y => x != y))
 theorem count_append (xs ys : List Bool) : count (xs ++ ys) = count xs + count ys := by simp [count, List.filter_append]
 theorem count_map (x : Bool) (ys : List Bool) : count (ys.map (fun y => x != y)) = if x then ys.length - count ys else count ys := by
  induction ys with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    have h : (ys.filter id).length <= ys.length := List.length_filter_le _ _
    cases x <;> cases y <;> simp_all [count] <;> omega
 theorem bridge (xs ys : List Bool) : count (combine xs ys) = count xs * (ys.length-count ys) + (xs.length-count xs)*count ys := by
  induction xs with
  | nil => simp [combine,count]
  | cons x xs ih =>
    have h : count xs <= xs.length := List.length_filter_le _ _
    rw [show combine (x::xs) ys = (ys.map (fun y => x != y)) ++ combine xs ys from rfl, count_append]
    rw [count_map,ih]
    have e : xs.length + 1 - count xs = (xs.length-count xs)+1 := by omega
    have e2 : xs.length + 1 - (count xs+1) = xs.length-count xs := by omega
    cases x
    case false =>
      simp only [Bool.false_eq_true, ite_false, List.length_cons]
      have ec : count (false::xs) = count xs := rfl
      rw [ec,e,Nat.add_mul]
      omega
    case true =>
      simp only [ite_true,List.length_cons]
      have ec : count (true::xs) = count xs+1 := rfl
      rw [ec,e2,Nat.add_mul]
      omega
 def localValues (cs : List (List Nat)) (a : Nat) := (List.range (cs.length+1)).map (localResponse cs a)
 def values (cs : List (List Nat)) (as : List Nat) := (indexedResponses cs as).map Prod.snd
 theorem valuesStep (cs : List (List Nat)) (a : Nat) (as : List Nat) : values cs (a::as) = combine (localValues cs a) (values cs as) := by
  simp only [values,indexedResponses,combine,localValues,List.map_flatMap,List.flatMap_map,List.map_map]
  rfl
 theorem countStep (cs : List (List Nat)) (a : Nat) (as : List Nat) : count (values cs (a::as)) = count (localValues cs a) * ((values cs as).length-count (values cs as)) + ((localValues cs a).length-count (localValues cs a))*count (values cs as) := by rw [valuesStep,bridge]
 theorem flatLength (xs : List Nat) (f : Nat -> List Bool) (n : Nat) (h : forall x, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,h,ih,Nat.succ_mul,Nat.add_comm]
 theorem lengthStep (cs : List (List Nat)) (a : Nat) (as : List Nat) : (values cs (a::as)).length = (cs.length+1)*(values cs as).length := by
  rw [valuesStep]
  unfold combine localValues
  rw [List.flatMap_map,flatLength _ _ (values cs as).length]
  · simp
  · intro x; simp
 theorem totalLength (cs : List (List Nat)) (as : List Nat) : (values cs as).length = (cs.length+1)^as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [lengthStep,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]
 def balance (xs : List Bool) : Int := (xs.length : Int) - 2*(count xs : Int)
 theorem scalarDouble (a b : Int) : a * (b * (2 * 2)) = 2 * (a * (b * 2)) := by ac_rfl
 theorem balanceStep (cs : List (List Nat)) (a : Nat) (as : List Nat) : balance (values cs (a::as)) = balance (localValues cs a) * balance (values cs as) := by
  have h1 : count (localValues cs a) <= (localValues cs a).length := List.length_filter_le _ _
  have h2 : count (values cs as) <= (values cs as).length := List.length_filter_le _ _
  have h3 : (localValues cs a).length = cs.length+1 := by simp [localValues]
  unfold balance
  rw [countStep,lengthStep,← h3]
  simp only [Int.natCast_mul,Int.natCast_add,Int.ofNat_sub h1,Int.ofNat_sub h2]
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add]
  simp only [← Int.mul_assoc]
  simp only [Int.mul_comm 2]
  simp only [Int.mul_left_comm, Int.mul_comm]
  rw [scalarDouble]
  omega
 def balanceProduct (cs : List (List Nat)) : List Nat -> Int
 | [] => 1
 | a::as => balance (localValues cs a) * balanceProduct cs as
 theorem balanceExact (cs : List (List Nat)) (as : List Nat) : balance (values cs as) = balanceProduct cs as := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [balanceStep,ih]; rfl
 theorem productBound (cs : List (List Nat)) (as : List Nat) (b : Nat) (h : forall a, a ∈ as -> (balance (localValues cs a)).natAbs <= b) : (balanceProduct cs as).natAbs <= b^as.length := by
  induction as with
  | nil => simp [balanceProduct]
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [balanceProduct,Int.natAbs_mul,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (b^as.length) b]
    exact Nat.mul_le_mul ha ht
 theorem globalLower (cs : List (List Nat)) (as : List Nat) (b : Nat) (h : forall a, a ∈ as -> (balance (localValues cs a)).natAbs <= b) : ((cs.length+1)^as.length : Nat) - (b^as.length : Nat) <= 2*count (values cs as) := by
  have hb := productBound cs as b h
  rw [← balanceExact] at hb
  have he : balance (values cs as) <= (balance (values cs as)).natAbs := Int.le_natAbs
  unfold balance at he hb
  rw [totalLength] at he hb
  omega
 theorem attaining (cs : List (List Nat)) (a b : Nat) (h : balance (localValues cs a) = (b : Int)) (k : Nat) : balance (values cs (List.replicate k a)) = (b : Int)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,balanceStep,h,ih,Int.pow_succ,Int.mul_comm]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
 theorem squareLocal : (List.range 512).all (fun a => decide ((balance (localValues square a)).natAbs <= 5)) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
 theorem pentagramLocal : (List.range 1024).all (fun a => decide ((balance (localValues pentagram a)).natAbs <= 4)) = true := by decide
 theorem squareMinimum (as : List Nat) (h : forall a, a ∈ as -> a < 512) : 7^as.length - 5^as.length <= 2*count (values square as) := by
  apply globalLower square as 5
  intro a ha
  have e := List.all_eq_true.mp squareLocal a (List.mem_range.mpr (h a ha))
  exact of_decide_eq_true e
 theorem pentagramMinimum (as : List Nat) (h : forall a, a ∈ as -> a < 1024) : 6^as.length - 4^as.length <= 2*count (values pentagram as) := by
  apply globalLower pentagram as 4
  intro a ha
  have e := List.all_eq_true.mp pentagramLocal a (List.mem_range.mpr (h a ha))
  exact of_decide_eq_true e
 theorem squareAttains (k : Nat) : 2*count (values square (List.replicate k 0)) = 7^k-5^k := by
  have e := attaining square 0 5 (by decide) k
  unfold balance at e
  rw [totalLength,List.length_replicate] at e
  simp only [show square.length+1 = 7 from rfl] at e
  have hp : (5^k : Nat) <= 7^k := Nat.pow_le_pow_left (by decide) _
  simp only [Int.natCast_pow] at e
  omega
 theorem pentagramAttains (k : Nat) : 2*count (values pentagram (List.replicate k 0)) = 6^k-4^k := by
  have e := attaining pentagram 0 4 (by decide) k
  unfold balance at e
  rw [totalLength,List.length_replicate] at e
  simp only [show pentagram.length+1 = 6 from rfl] at e
  have hp : (4^k : Nat) <= 6^k := Nat.pow_le_pow_left (by decide) _
  simp only [Int.natCast_pow] at e
  omega
 def sign (b : Bool) : Int := if b then -1 else 1
 theorem signComposition (a b : Bool) : sign (a != b) = sign a * sign b := by cases a <;> cases b <;> decide
 def signedProduct (cs : List (List Nat)) : List Nat -> List Nat -> Int
 | a::as,i::is => sign (localResponse cs a i) * signedProduct cs as is
 | _,_ => 1
 theorem signCorrespondence (cs : List (List Nat)) (as q : List Nat) : sign (actualResponse cs as q) = signedProduct cs as q := by
  induction as generalizing q with
  | nil => cases q <;> rfl
  | cons a as ih => cases q with
    | nil => rfl
    | cons i q => rw [actualResponse,signComposition,ih]; rfl
 theorem emptyPositive (cs : List (List Nat)) (as : List Nat) : actualResponse cs as (List.replicate as.length 0) = false := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [List.replicate_succ,actualResponse,localResponse,ih]
#print axioms signCorrespondence
#print axioms emptyPositive
#print axioms squareMinimum
#print axioms pentagramMinimum
#print axioms squareAttains
#print axioms pentagramAttains
#print axioms globalLower
#print axioms attaining
#print axioms balanceExact
#print axioms totalLength
#print axioms countStep
#print axioms unique
#print axioms complete
#print axioms entryCorrect
#print axioms actualBinding
#print axioms squareIdentity
#print axioms pentagramIdentity
#print axioms capacity
#print axioms autoFaithful
end ExternalAudit017


namespace ExternalAudit033
 def encodeChoice {m : Nat} : Option (Fin m) -> Fin (m+1)
 | none => ⟨0, by omega⟩
 | some c => ⟨c.val+1, by have := c.isLt; omega⟩
 def decodeChoice {m : Nat} (i : Fin (m+1)) : Option (Fin m) :=
  if h : i.val = 0 then none else some ⟨i.val-1, by have := i.isLt; omega⟩
 theorem recoverChoice {m : Nat} (c : Option (Fin m)) : decodeChoice (encodeChoice c) = c := by
  cases c with
  | none => rfl
  | some c => simp [decodeChoice,encodeChoice]
 theorem recoverIndex {m : Nat} (i : Fin (m+1)) : encodeChoice (decodeChoice i) = i := by
  unfold decodeChoice
  split
  next h => apply Fin.ext; exact h.symm
  next h => apply Fin.ext; simp [encodeChoice]; omega
 theorem recoverTuple {k m : Nat} (q : Fin k -> Option (Fin m)) : (fun i => decodeChoice (encodeChoice (q i))) = q := by
  funext i; exact recoverChoice (q i)
 theorem recoverTupleIndex {k m : Nat} (q : Fin k -> Fin (m+1)) : (fun i => encodeChoice (decodeChoice (q i))) = q := by
  funext i; exact recoverIndex (q i)
 def tupleList {k m : Nat} (q : Fin k -> Option (Fin m)) : List Nat := List.ofFn (fun i => (encodeChoice (q i)).val)
 theorem tupleLength {k m : Nat} (q : Fin k -> Option (Fin m)) : (tupleList q).length = k := by simp [tupleList]
 theorem tupleFaithful {k m : Nat} (q r : Fin k -> Option (Fin m)) (h : tupleList q = tupleList r) : q = r := by
  funext i
  have e := congrArg (fun l : List Nat => l[i.val]?) h
  simp [tupleList, i.isLt] at e
  have ee : encodeChoice (q i) = encodeChoice (r i) := Fin.ext e
  have er := congrArg decodeChoice ee
  simpa only [recoverChoice] using er
#print axioms tupleFaithful
#print axioms tupleLength
#print axioms recoverTuple
#print axioms recoverTupleIndex
end ExternalAudit033
namespace ExternalAudit033
open SignalY ExternalAudit017
open SignalY.Recovery
 theorem tupleBound {k m : Nat} (q : Fin k -> Option (Fin m)) (a : Nat) (ha : a ∈ tupleList q) : a < m+1 := by
  unfold tupleList at ha
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
  rw [← hi]
  exact (encodeChoice (q i)).isLt
 theorem unifiedCarrier {k m : Nat} (q r : Fin k -> Option (Fin m)) (hm : m+1 <= 9) (h : decode (2*(tupleList q).length) (nested (m+1) (tupleList q)) = decode (2*(tupleList q).length) (nested (m+1) (tupleList r))) : q = r := by
  apply tupleFaithful q r
  exact autoFaithful (m+1) (tupleList q) (tupleList r) hm (by simp [tupleLength]) (tupleBound q) (tupleBound r) h
#print axioms unifiedCarrier
end ExternalAudit033
namespace ExternalAudit017
 theorem emptyEntry (cs : List (List Nat)) (as : List Nat) : (List.replicate as.length 0,false) ∈ indexedResponses cs as := by
  have h := complete cs as (List.replicate as.length 0) (by simp) (by intro i hi; have e : i = 0 := (List.mem_replicate.mp hi).2; omega)
  rw [emptyPositive] at h
  exact h
 def nonemptyEntries (cs : List (List Nat)) (as : List Nat) := (indexedResponses cs as).filter (fun p => p.1 != List.replicate as.length 0)
 theorem exclusionCount (cs : List (List Nat)) (as : List Nat) : count ((nonemptyEntries cs as).map Prod.snd) = count (values cs as) := by
  unfold count nonemptyEntries values
  rw [List.filter_map, List.filter_map, List.filter_filter]
  congr 1
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro p hp
  obtain ⟨hl,he⟩ := entryCorrect cs as p.1 p.2 hp
  by_cases h : p.1 = List.replicate as.length 0
  · rw [h,emptyPositive] at he
    simp [h,← he]
  · simp [h]
#print axioms exclusionCount
end ExternalAudit017