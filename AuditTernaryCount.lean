import AuditTernaryRule
import SignalY.ExactSubset
namespace SignalY.Audit.TernaryRule
open SignalY.Recovery
open Tracework.RecursiveGrowth

def pack (n : Nat) (p : Rule n) : Word (n*(n+1)) :=
  word (n*(n+1)) (fun k =>
    let i : Fin n := ⟨k.val/(n+1), by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<n+1)).2
      exact k.isLt⟩
    if h : k.val%(n+1)<n then p.matrix i ⟨k.val%(n+1),h⟩ else p.translation i)

def unpack (n : Nat) (w : Word (n*(n+1))) : Rule n :=
  ⟨fun i j => coords _ w ⟨i.val*(n+1)+j.val, by
      have h := Nat.mul_le_mul_right (n+1) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h
      have hj := j.isLt
      omega⟩,
   fun i => coords _ w ⟨i.val*(n+1)+n, by
      have h := Nat.mul_le_mul_right (n+1) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h
      omega⟩⟩

theorem unpack_pack (n : Nat) (p : Rule n) : unpack n (pack n p) = p := by
  have key (i : Fin n) (j : Nat) (hj : j<n+1) :
      (i.val*(n+1)+j)/(n+1)=i.val ∧ (i.val*(n+1)+j)%(n+1)=j := by
    rw [Nat.mul_comm i.val (n+1), Nat.add_comm]
    constructor
    · rw [Nat.add_mul_div_left _ _ (by omega : 0<n+1), Nat.div_eq_of_lt hj]; omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hm : (unpack n (pack n p)).matrix = p.matrix := by
    funext i j
    unfold unpack pack
    rw [coords_word]
    have e := key i j.val (by have := j.isLt; omega)
    simp only [e.1,e.2,j.isLt,dif_pos]
  have ht : (unpack n (pack n p)).translation = p.translation := by
    funext i
    unfold unpack pack
    rw [coords_word]
    have e := key i n (by omega)
    simp [e.1,e.2]
  cases p
  cases e : unpack n (pack n { matrix := _, translation := _ }) <;> simp_all

theorem exact_meet {n : Nat} (p q : Rule n → Prop) :
    Growth.image (pack n) (Growth.meet p q) =
    Growth.meet (Growth.image (pack n) p) (Growth.image (pack n) q) :=
  Growth.meet_preserved _ (fun a b h => (unpack_pack n a).symm.trans
    ((congrArg (unpack n) h).trans (unpack_pack n b))) p q

#print axioms unpack_pack
#print axioms exact_meet
theorem pack_unpack (n : Nat) (w : Word (n*(n+1))) :
    pack n (unpack n w) = w := by
  apply (fun h : coords _ (pack n (unpack n w)) = coords _ w =>
    (word_coords _ _).symm.trans ((congrArg (word _) h).trans (word_coords _ _)))
  funext k
  unfold pack
  rw [coords_word]
  dsimp
  split
  · rename_i h
    unfold unpack
    apply congrArg (coords _ w)
    apply Fin.ext
    dsimp
    have e := Nat.mod_add_div k.val (n+1)
    rw [Nat.mul_comm (n+1) (k.val/(n+1))] at e
    omega
  · rename_i h
    unfold unpack
    apply congrArg (coords _ w)
    apply Fin.ext
    dsimp
    have e := Nat.mod_add_div k.val (n+1)
    rw [Nat.mul_comm (n+1) (k.val/(n+1))] at e
    have hm := Nat.mod_lt k.val (by omega : 0<n+1)
    omega

def ruleIndex (n : Nat) (p : Rule n) : Fin (3^(n*(n+1))) :=
  ⟨encode _ (pack n p),bounded _ _⟩
def indexRule (n : Nat) (i : Fin (3^(n*(n+1)))) : Rule n :=
  unpack n (decode _ i.val)

theorem index_roundtrip (n : Nat) (p : Rule n) : indexRule n (ruleIndex n p) = p := by
  unfold indexRule ruleIndex
  rw [recover,unpack_pack]

theorem rule_roundtrip (n : Nat) (i : Fin (3^(n*(n+1)))) : ruleIndex n (indexRule n i) = i := by
  apply Fin.ext
  change encode _ (pack n (unpack n (decode _ i.val))) = i.val
  rw [pack_unpack,reconstruct _ _ i.isLt]

#print axioms pack_unpack
#print axioms index_roundtrip
#print axioms rule_roundtrip
end SignalY.Audit.TernaryRule