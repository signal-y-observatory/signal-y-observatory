import SignalY.Recovery
import SignalY.AffineGrowth

/-! R130 §§2.10.9–11, physical pages 26–27.
    The original recursive Word is retained. Integer encoding through a residue
    is distinct from coordinatewise arithmetic on those same words. -/
namespace SignalY.Manuscript.R130.WordBoundary
open SignalY.Recovery

def digitOfInt (a : Int) : Fin 3 :=
  ⟨(a % 3).toNat, by omega⟩

theorem reduction_preserves_third (a b : Int) :
    digitOfInt (a+a-b) = digitOfInt a + digitOfInt a - digitOfInt b := by
  apply Fin.ext
  simp only [digitOfInt, Fin.val_add, Fin.val_sub]
  omega

theorem reduction_not_injective : ∃ a b : Int, a ≠ b ∧ digitOfInt a = digitOfInt b :=
  ⟨0, 3, by decide, rfl⟩

def modulus (n : Nat) : Int := 3^n
def value {n : Nat} (w : Word n) : Int := (encode n w : Int)
def wordOfInt (n : Nat) (a : Int) : Word n := decode n (a % modulus n).toNat
def positionalMove (n : Nat) (d : Int) (w : Word n) : Word n :=
  wordOfInt n (value w + d)

theorem positive_modulus (n : Nat) : 0 < modulus n := Int.pow_pos (by decide)

theorem wordOfInt_value (n : Nat) (a : Int) :
    value (wordOfInt n a) = a % modulus n := by
  have hn := Int.emod_nonneg a (Int.ne_of_gt (positive_modulus n))
  have hc := Int.toNat_of_nonneg hn
  have hb : (a % modulus n).toNat < 3^n := by
    have h := Int.emod_lt_of_pos a (positive_modulus n)
    rw [← hc] at h
    unfold modulus at h
    exact_mod_cast h
  change (encode n (decode n (a % modulus n).toNat) : Int) = _
  rw [reconstruct n _ hb]
  exact hc

theorem value_injective {n : Nat} {u v : Word n} (h : value u = value v) :
    u = v := by
  have h' : encode n u = encode n v := Int.ofNat_inj.mp h
  have h'' := congrArg (decode n) h'
  simpa only [recover] using h''

theorem positional_move_value (n : Nat) (d : Int) (w : Word n) :
    value (positionalMove n d w) = (value w + d) % modulus n :=
  wordOfInt_value n _

theorem integer_translation_commutes (n : Nat) (a d : Int) :
    positionalMove n d (wordOfInt n a) = wordOfInt n (a+d) := by
  apply value_injective
  rw [positional_move_value, wordOfInt_value, wordOfInt_value, Int.emod_add_emod]

theorem locked_pair_residue (n : Nat) (a b r : Int) (hl : b-a=r) :
    positionalMove n r (wordOfInt n a) = wordOfInt n b := by
  rw [integer_translation_commutes, show a+r=b by omega]

theorem locked_common_translation (n : Nat) (a b r d : Int) (hl : b-a=r) :
    (positionalMove n d (wordOfInt n a), positionalMove n d (wordOfInt n b)) =
      (wordOfInt n (a+d), wordOfInt n (b+d)) ∧
    positionalMove n r (wordOfInt n (a+d)) = wordOfInt n (b+d) := by
  constructor
  · exact Prod.ext (integer_translation_commutes n a d)
      (integer_translation_commutes n b d)
  · exact locked_pair_residue n _ _ r (by omega)

def addCoordinates : (n : Nat) → Word n → Word n → Word n
  | 0, _, _ => ()
  | n+1, (a,u), (b,v) => (a+b,addCoordinates n u v)

/-- Digits are least significant first: 2 + 1 is (0,1) when the carry is kept. -/
theorem two_digit_carry :
    encode 2 (addCoordinates 2 (decode 2 2) (decode 2 1)) = 0 ∧
    encode 2 (positionalMove 2 1 (decode 2 2)) = 3 := by
  constructor <;> rfl

theorem two_digit_operations_differ :
    addCoordinates 2 (decode 2 2) (decode 2 1) ≠ positionalMove 2 1 (decode 2 2) := by
  intro h
  have hval := congrArg (encode 2) h
  rw [two_digit_carry.1, two_digit_carry.2] at hval
  omega

#print axioms reduction_preserves_third
#print axioms reduction_not_injective
#print axioms integer_translation_commutes
#print axioms locked_common_translation
#print axioms two_digit_operations_differ
end SignalY.Manuscript.R130.WordBoundary
