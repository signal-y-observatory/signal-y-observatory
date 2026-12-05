import SignalY.AllDepthCenter
import SignalY.ScalarTerminalCenter

/-! §7.325.3: specialize the all-depth row-residue theorem to uniform
exponents and construct a reversible code for the normalized center. -/
namespace SignalY.UniformCentralStages
open SignalY.SecondCenterCoefficients SignalY.SecondCenterMatrixReturns
open SignalY.HigherCenterScalar
open SignalY.SecondCenterGroupDiscrepancy SignalY.AllDepthAnnihilator SignalY.AllDepthCenter
open SignalY.InvisibleEndomorphisms SignalY.ExactInvisibleAnnihilator

def uniform (n a : Nat) : Fin n → Nat := fun _ => a

def UniformShape {n : Nat} (p : Int) (a k : Nat) (N : Matrix n) :=
  ∃ s : Int, p ∣ s ∧ ∀ i j, p^(a-k) ∣ N i j - (if i=j then s else 0)

theorem uniform_precision (n a : Nat) (m : Fin n) (k : Nat) (i j : Fin n) :
    precision (uniform n a) m k i j = a-k := by
  simp [precision, height, uniform]

theorem shape_equiv {n : Nat} (p : Int) (a k : Nat) (m : Fin n) (N : Matrix n) :
    ScalarRemainder p (uniform n a) m k N ↔ UniformShape p a k N := by
  simp only [ScalarRemainder,OnJ,UniformShape,uniform_precision,matSub,scalarMatrix]

theorem uniform_stage {n : Nat} (p : Int) (hp : p ≠ 0) (a k d : Nat)
    (m : Fin n) (hpos : 0 < k) (hbound : a ≤ d+1) (N : Matrix n)
    (hn : Admitted p (uniform n a) N) :
    (GroupLayer p (uniform n a) d k N ↔ UniformShape p a k N) ∧
    (LieLayer p (uniform n a) k N ↔ UniformShape p a k N) := by
  cases k with
  | zero => omega
  | succ k =>
    have h := joint_layer_and_scalar p hp (uniform n a) m (fun _ => Nat.le_refl a) d
      (fun _ => hbound) k N hn
    have s := h.2.2.trans (shape_equiv p a (k+1) m N)
    exact ⟨h.1.trans s,h.2.1.trans s⟩

theorem uniform_admitted {n : Nat} (p : Int) (a : Nat) (N : Matrix n) :
    Admitted p (uniform n a) N ↔ ∀ i j, p ∣ N i j := by
  have eq : a+1-a=1 := by omega
  simp [Admitted,Allowed,InvisibleCoefficient,uniform,eq,Int.pow_one]

theorem count_exponent (n a k : Nat) (h : k < a) (hn : 0 < n) :
    a-k-1+k*(n*n) = a-1+k*(n*n-1) := by
  have hp : 0 < n*n := Nat.mul_pos hn hn
  have ex : k*(n*n) = k*(n*n-1)+k := by
    conv => lhs; rw [show n*n=(n*n-1)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

abbrev Normal (p n a : Nat) := Fin n → Fin n → Fin (p^a)
def asInt {p n a : Nat} (M : Normal p n a) : Matrix n := fun i j => (M i j).val
def LowForm {p n a : Nat} (k : Nat) (m : Fin n) (M : Normal p n a) :=
  (p ∣ (M m m).val % p^(a-k)) ∧
  ∀ i j, (M i j).val % p^(a-k) = if i=j then (M m m).val % p^(a-k) else 0

theorem mod_eq_iff_diff (d : Nat) (x y : Int) :
    x % (d : Int) = y % (d : Int) ↔ (d : Int) ∣ x-y :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

theorem low_has_shape {p n a : Nat} (k : Nat) (m : Fin n) (M : Normal p n a) :
    LowForm k m M ↔ UniformShape (p : Int) a k (asInt M) := by
  let d := p^(a-k)
  constructor
  · intro h
    let r := (M m m).val%d
    refine ⟨(r:Int),Int.ofNat_dvd.2 h.1,fun i j => ?_⟩
    simp only [← Int.natCast_pow]
    apply (mod_eq_iff_diff d _ _).1
    by_cases eq : i=j
    · rw [ite_eq_left eq]
      change ((M i j).val : Int) % (d : Int) = (r:Int)%(d:Int)
      rw [← Int.natCast_emod,← Int.natCast_emod,Nat.mod_mod]
      exact congrArg Int.ofNat (by simpa [eq] using h.2 i j)
    · rw [ite_eq_right eq]
      change ((M i j).val : Int) % (d : Int) = 0 % (d:Int)
      rw [← Int.natCast_emod,Int.zero_emod]
      exact congrArg Int.ofNat (by simpa [eq] using h.2 i j)
  · rintro ⟨s,hs,h⟩
    have diag : ((M m m).val : Int) % (d : Int) = s % (d : Int) := by
      apply (mod_eq_iff_diff d _ _).2
      simpa [d,asInt,← Int.natCast_pow] using h m m
    have hd (i j : Fin n) :
        ((M i j).val : Int) % (d : Int) = (if i=j then s else 0) % (d : Int) :=
      (mod_eq_iff_diff d _ _).2 (by simpa [d,asInt,← Int.natCast_pow] using h i j)
    refine ⟨?_,fun i j => ?_⟩
    · apply Int.ofNat_dvd.1
      rw [Int.natCast_emod,diag]
      -- The divisor p is required only when the modulus is a positive p-power.
      by_cases hk : a-k=0
      · have e : (d : Int)=1 := by simp [d,hk]
        rw [e,Int.emod_one]
        exact Int.dvd_zero _
      · have dd : (p : Int) ∣ (d : Int) := Int.ofNat_dvd.2 (by
          simpa [d] using Nat.pow_dvd_pow p (show 1≤a-k by omega))
        apply Int.dvd_of_emod_eq_zero
        rw [Int.emod_emod_of_dvd _ dd,Int.emod_eq_zero_of_dvd hs]
    · by_cases eq : i=j
      · rw [ite_eq_left eq]
        apply Int.ofNat_inj.mp
        simp only [Int.natCast_emod]
        exact (by simpa only [ite_eq_left eq] using hd i j : _ = s % (d:Int)).trans diag.symm
      · rw [ite_eq_right eq]
        apply Int.ofNat_inj.mp
        simp only [Int.natCast_emod]
        simpa only [ite_eq_right eq,Int.zero_emod,Int.natCast_zero,d] using hd i j

theorem low_admitted {p n a : Nat} (k : Nat) (hl : k<a) (m : Fin n) (M : Normal p n a)
    (h : LowForm k m M) : Admitted (p : Int) (uniform n a) (asInt M) := by
  rw [uniform_admitted]
  intro i j
  apply Int.ofNat_dvd.2
  apply (Nat.dvd_mod_iff (by simpa using Nat.pow_dvd_pow p (show 1≤a-k by omega))).1
  rw [h.2 i j]
  split
  · exact h.1
  · exact Nat.dvd_zero _

theorem normalized_stage {p n a : Nat} (hp : 0 < p) (k d : Nat) (m : Fin n)
    (hpos : 0<k) (hl : k<a) (hd : a≤d+1) (M : Normal p n a) :
    (Admitted (p : Int) (uniform n a) (asInt M) ∧ GroupLayer (p : Int) (uniform n a) d k (asInt M)
      ↔ LowForm k m M) ∧
    (Admitted (p : Int) (uniform n a) (asInt M) ∧ LieLayer (p : Int) (uniform n a) k (asInt M)
      ↔ LowForm k m M) := by
  have admitted (h : LowForm k m M) := low_admitted k hl m M h
  have h (adm : Admitted (p : Int) (uniform n a) (asInt M)) :=
    uniform_stage (p : Int) (by omega) a k d m hpos hd (asInt M) adm
  have f := low_has_shape k m M
  exact ⟨⟨fun x => f.2 ((h x.1).1.1 x.2),fun x => ⟨admitted x,(h (admitted x)).1.2 (f.1 x)⟩⟩,
    ⟨fun x => f.2 ((h x.1).2.1 x.2),fun x => ⟨admitted x,(h (admitted x)).2.2 (f.1 x)⟩⟩⟩

abbrev StageParts (p n a k : Nat) :=
  Fin (p^(a-k-1)) × (Fin n → Fin n → Fin (p^k))

theorem tot_power (p a k : Nat) (h : k≤a) : p^(a-k)*p^k=p^a := by
  rw [← Nat.pow_add,show a-k+k=a by omega]

theorem low_bound (p a k : Nat) (hp : 0<p) (hk : k<a) (r : Fin (p^(a-k-1))) :
    p*r.val < p^(a-k) := by
  have h := Nat.mul_lt_mul_of_pos_left r.isLt hp
  rw [← Nat.pow_succ',show (a-k-1).succ=a-k by omega] at h
  exact h

def lowDigit (p a k : Nat) (hp : 0<p) (hk : k<a) (r : Fin (p^(a-k-1)))
    (isDiag : Bool) : Fin (p^(a-k)) := ⟨if isDiag then p*r.val else 0, by
  split
  · exact low_bound p a k hp hk r
  · exact Nat.pow_pos hp⟩

def encodeRows (p n a k : Nat) (hp : 0<p) (hk : k<a) (r : StageParts p n a k) :
    Normal p n a := fun i j =>
  Fin.cast (tot_power p a k (by omega))
    (joinRadix (lowDigit p a k hp hk r.1 (decide (i=j))) (r.2 i j))

theorem encoded_low (p n a k : Nat) (hp : 0<p) (hk : k<a) (r : StageParts p n a k) (i j : Fin n) :
    (encodeRows p n a k hp hk r i j).val % p^(a-k) = if i=j then p*r.1.val else 0 := by
  have h := congrArg Fin.val (low_join (Nat.pow_pos hp) (lowDigit p a k hp hk r.1 (decide (i=j))) (r.2 i j))
  change (encodeRows p n a k hp hk r i j).val % p^(a-k) = _ at h
  by_cases eq : i=j <;> simpa [lowDigit,eq] using h

theorem encoded_high (p n a k : Nat) (hp : 0<p) (hk : k<a) (r : StageParts p n a k) (i j : Fin n) :
    (encodeRows p n a k hp hk r i j).val / p^(a-k) = (r.2 i j).val :=
  congrArg Fin.val (high_join (Nat.pow_pos hp) (lowDigit p a k hp hk r.1 (decide (i=j))) (r.2 i j))

def writeStage (p n a k : Nat) (hp : 0<p) (hk : k<a) (m : Fin n) (r : StageParts p n a k) :
    {M : Normal p n a // LowForm k m M} := by
  refine ⟨encodeRows p n a k hp hk r, ?_⟩
  unfold LowForm
  simp only [encoded_low]
  exact ⟨Nat.dvd_mul_right _ _,fun _ _ => rfl⟩

def readStage (p n a k : Nat) (hp : 0<p) (hk : k<a) (m : Fin n)
    (M : {M : Normal p n a // LowForm k m M}) : StageParts p n a k :=
  (⟨((M.val m m).val % p^(a-k))/p,by
      apply (Nat.div_lt_iff_lt_mul hp).2
      rw [← Nat.pow_succ,show (a-k-1).succ=a-k by omega]
      exact Nat.mod_lt _ (Nat.pow_pos hp)⟩,
    fun i j => highRadix (Nat.pow_pos hp) ((M.val i j).cast (tot_power p a k (by omega)).symm))

theorem read_write (p n a k : Nat) (hp : 0<p) (hk : k<a) (m : Fin n) (r : StageParts p n a k) :
    readStage p n a k hp hk m (writeStage p n a k hp hk m r) = r := by
  apply Prod.ext
  · apply Fin.ext
    change ((encodeRows p n a k hp hk r m m).val%p^(a-k))/p = r.1.val
    rw [encoded_low,ite_eq_left rfl,Nat.mul_comm p,Nat.mul_div_cancel _ hp]
  · funext i j
    apply Fin.ext
    exact encoded_high p n a k hp hk r i j

theorem write_read (p n a k : Nat) (hp : 0<p) (hk : k<a) (m : Fin n)
    (M : {M : Normal p n a // LowForm k m M}) :
    writeStage p n a k hp hk m (readStage p n a k hp hk m M) = M := by
  apply Subtype.ext
  funext i j
  apply Fin.ext
  let x := (M.val i j).val
  let d := p^(a-k)
  let s := (M.val m m).val%d
  change (if decide (i=j) then p*(s/p) else 0)+d*(x/d)=x
  have hv : (if decide (i=j) then p*(s/p) else 0) = x%d := by
    rw [Nat.mul_comm p,Nat.div_mul_cancel M.property.1,M.property.2 i j]
    by_cases hh : i=j <;> simp [hh]
  rw [hv]
  exact Nat.mod_add_div x d

def matrixDigitsCodec (p n k : Nat) (hp : 0<p) :
    FiniteCodec (Fin n → Fin n → Fin (p^k)) (p^(k*(n*n))) := by
  let row := powerCodec p hp n (fun _ => k)
  let inner : FiniteCodec (Fin n → Fin (p^k)) (p^(n*k)) :=
    (congrArg (p^·) (count_const n k)) ▸ row
  let out := powerCodec p hp n (fun _ => n*k)
  have exp : sumDepth (fun _ : Fin n => n*k) = k*(n*n) := by
    rw [count_const]; ac_rfl
  have outer : FiniteCodec (Fin n → Fin (p^(n*k))) (p^(k*(n*n))) :=
    (congrArg (p^·) exp) ▸ out
  refine ⟨fun x => outer.encode (fun i => inner.encode (x i)),
    fun c i => inner.decode (outer.decode c i),?_,?_⟩
  · intro x
    funext i
    rw [outer.left,inner.left]
  · intro c
    have h : (fun i => inner.encode (inner.decode (outer.decode c i))) = outer.decode c :=
      funext (fun i => inner.right _)
    exact (congrArg outer.encode h).trans (outer.right c)

def lowStageCodec (p n a k : Nat) (hp : 0<p) (hk : k<a) (m : Fin n) :
    FiniteCodec {M : Normal p n a // LowForm k m M} (p^(a-1+k*(n*n-1))) := by
  let hi := matrixDigitsCodec p n k hp
  let F := readStage p n a k hp hk m
  let B := writeStage p n a k hp hk m
  have pos : 0<n := Nat.zero_lt_of_lt m.isLt
  have hlo : 0<p^(a-k-1) := Nat.pow_pos hp
  rw [← count_exponent n a k hk pos,Nat.pow_add]
  refine ⟨fun M => joinRadix (F M).1 (hi.encode (F M).2),
    fun r => B (lowRadix hlo r,hi.decode (highRadix hlo r)),?_,?_⟩
  · intro M
    rw [low_join,high_join,hi.left]
    exact write_read p n a k hp hk m M
  · intro r
    have eq : F (B (lowRadix hlo r,hi.decode (highRadix hlo r))) =
        (lowRadix hlo r,hi.decode (highRadix hlo r)) :=
      read_write p n a k hp hk m _
    change joinRadix (F (B _)).1 (hi.encode (F (B _)).2) = _
    rw [eq,hi.right,join_low_high]

def transferCodec {A : Type} {n : Nat} {P Q : A → Prop}
    (iff : ∀ x, P x ↔ Q x) (c : FiniteCodec {x : A // Q x} n) :
    FiniteCodec {x : A // P x} n := by
  let f (x : {x : A // P x}) : {x : A // Q x} := ⟨x.val,(iff x.val).1 x.property⟩
  let g (x : {x : A // Q x}) : {x : A // P x} := ⟨x.val,(iff x.val).2 x.property⟩
  refine ⟨fun x => c.encode (f x),fun i => g (c.decode i),?_,?_⟩
  · intro x
    rw [c.left]
  · intro i
    have eq : f (g (c.decode i)) = c.decode i := Subtype.ext rfl
    rw [eq,c.right]

def uniformGroupCodec (p n a k d : Nat) (hp : 0<p) (hpos : 0<k) (hk : k<a) (hd : a≤d+1)
    (m : Fin n) : FiniteCodec {M : Normal p n a //
      Admitted (p : Int) (uniform n a) (asInt M) ∧ GroupLayer (p : Int) (uniform n a) d k (asInt M)}
      (p^(a-1+k*(n*n-1))) :=
  transferCodec (fun M => (normalized_stage hp k d m hpos hk hd M).1) (lowStageCodec p n a k hp hk m)

def uniformLieCodec (p n a k d : Nat) (hp : 0<p) (hpos : 0<k) (hk : k<a) (hd : a≤d+1)
    (m : Fin n) : FiniteCodec {M : Normal p n a //
      Admitted (p : Int) (uniform n a) (asInt M) ∧ LieLayer (p : Int) (uniform n a) k (asInt M)}
      (p^(a-1+k*(n*n-1))) :=
  transferCodec (fun M => (normalized_stage hp k d m hpos hk hd M).2) (lowStageCodec p n a k hp hk m)

theorem uniform_saturates {n : Nat} (p : Int) (hp : p ≠ 0) (a k d : Nat)
    (m : Fin n) (hpos : 0 < k) (bound : a ≤ k+1) (hd : a ≤ d+1) (N : Matrix n)
    (hn : Admitted p (uniform n a) N) :
    GroupLayer p (uniform n a) d k N ∧ LieLayer p (uniform n a) k N := by
  have hh := (uniform_admitted p a N).1 hn
  have shape : UniformShape p a k N := by
    refine ⟨0,Int.dvd_zero _,fun i j => ?_⟩
    have h := Int.dvd_trans (pow_le_dvd p (show a-k≤1 by omega)) (show p^1 ∣ N i j by
      simpa only [Int.pow_one] using hh i j)
    simpa using h
  have s := uniform_stage p hp a k d m hpos hd N hn
  exact ⟨s.1.2 shape,s.2.2 shape⟩

theorem cyclic_all_positive (p : Int) (hp : p ≠ 0) (a k d : Nat)
    (hpos : 0 < k) (hd : a≤d+1) (N : Matrix 1) (hn : Admitted p (uniform 1 a) N) :
    GroupLayer p (uniform 1 a) d k N ∧ LieLayer p (uniform 1 a) k N := by
  have shape : UniformShape p a k N := by
    refine ⟨N 0 0,(uniform_admitted p a N).1 hn 0 0,fun i j => ?_⟩
    have hi : i=0 := Fin.ext (by have hh := i.isLt; omega)
    have hj : j=0 := Fin.ext (by have hh := j.isLt; omega)
    simp [hi,hj]
  have s := uniform_stage p hp a k d (0 : Fin 1) hpos hd N hn
  exact ⟨s.1.2 shape,s.2.2 shape⟩

#print axioms uniform_stage
#print axioms normalized_stage
#print axioms uniformGroupCodec
#print axioms uniformLieCodec
#print axioms uniform_saturates
#print axioms cyclic_all_positive
end SignalY.UniformCentralStages
