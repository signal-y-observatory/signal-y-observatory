import Lean
namespace SignalY.Recovery
 def Word : Nat → Type
 | 0 => Unit
 | n+1 => Fin 3 × Word n
 def encode : (n : Nat) → Word n → Nat
 | 0, _ => 0
 | n+1, (d,w) => d.val + 3 * encode n w
 def decode : (n : Nat) → Nat → Word n
 | 0, _ => ()
 | n+1, r => (⟨r % 3, Nat.mod_lt _ (by decide)⟩, decode n (r / 3))
 theorem recover : ∀ n (w : Word n), decode n (encode n w) = w := by
   intro n
   induction n with
   | zero => intro w; cases w; rfl
   | succ n ih =>
     intro w
     rcases w with ⟨d,w⟩
     have hd := d.isLt
     have hm : (d.val + 3 * encode n w) % 3 = d.val := by omega
     have hq : (d.val + 3 * encode n w) / 3 = encode n w := by omega
     simp only [encode, decode]
     apply Prod.ext
     · exact Fin.ext hm
     · rw [hq, ih]
 theorem bounded : ∀ n (w : Word n), encode n w < 3^n := by
   intro n
   induction n with
   | zero => intro w; cases w; decide
   | succ n ih =>
     intro w
     rcases w with ⟨d,w⟩
     have h := ih w
     have hd := d.isLt
     simp only [encode, Nat.pow_succ]
     omega
 theorem reconstruct : ∀ n r, r < 3^n → encode n (decode n r) = r := by
   intro n
   induction n with
   | zero => intro r h; simp only [encode]; omega
   | succ n ih =>
     intro r h
     have hq : r / 3 < 3^n := by rw [Nat.pow_succ] at h; omega
     simp only [encode, decode]
     rw [ih _ hq]
     omega
end SignalY.Recovery
namespace SignalY.Recovery
 def truncate : (n k : Nat) → Word (k+n) → Word n
 | 0, _, _ => ()
 | n+1, k, w => (w.1, truncate n k w.2)
 theorem truncate_decode : ∀ n k r, truncate n k (decode (k+n) r) = decode n r := by
   intro n
   induction n with
   | zero => intro k r; rfl
   | succ n ih => intro k r; exact congrArg (fun w : Word n => ((⟨r % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3), w)) (ih k (r / 3))
 theorem encode_decode_mod : ∀ n r, encode n (decode n r) = r % 3^n := by
   intro n
   induction n with
   | zero => intro r; simp [encode, Nat.mod_one]
   | succ n ih =>
     intro r
     simp only [encode, decode, Nat.pow_succ]
     rw [ih, Nat.mul_comm (3^n) 3]
     exact Nat.mod_mul.symm
end SignalY.Recovery
namespace SignalY.Recovery
 theorem connected_parent (n k : Nat) (w : Word (k+n)) : encode n (truncate n k w) = encode (k+n) w % 3^n := by
   have h := truncate_decode n k (encode (k+n) w)
   rw [recover] at h
   rw [h, encode_decode_mod]
end SignalY.Recovery
