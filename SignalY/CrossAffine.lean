import Lean
namespace Tracework.Affine
 abbrev P := Fin 3 × Fin 3
 def third (a b : P) : P := (a.1+a.1-b.1,a.2+a.2-b.2)
 def Closed (s : P → Prop) := ∀ a b, s a → s b → s (third a b)
 def Hull (s : P → Prop) (x : P) := ∀ t : P → Prop, Closed t → (∀ y, s y → t y) → t x
 theorem hull_extensive (s : P → Prop) (x : P) (h : s x) : Hull s x := fun _ _ ht => ht x h
 theorem hull_closed (s : P → Prop) : Closed (Hull s) := by
   intro a b ha hb t ht hs
   exact ht a b (ha t ht hs) (hb t ht hs)
 theorem hull_least (s t : P → Prop) (ht : Closed t) (h : ∀ x, s x → t x) : ∀ x, Hull s x → t x := fun _ hx => hx t ht h
 theorem meet_closed (s t : P → Prop) (hs : Closed s) (ht : Closed t) : Closed (fun x => s x ∧ t x) := by
   intro a b ha hb
   exact ⟨hs a b ha.1 hb.1,ht a b ha.2 hb.2⟩
 theorem hull_idempotent (s : P → Prop) (x : P) : Hull (Hull s) x ↔ Hull s x := by
   constructor
   · intro h; exact h (Hull s) (hull_closed s) (fun _ hy => hy)
   · exact hull_extensive (Hull s) x
 theorem hull_adds_point : Hull (fun x : P => x = (0,0) ∨ x = (1,0)) (2,0) := by
   intro t ht hs
   have h := ht (0,0) (1,0) (hs _ (Or.inl rfl)) (hs _ (Or.inr rfl))
   exact h
 theorem outside_union : ¬ ((2,0) : P) = (0,0) ∧ ¬ ((2,0) : P) = (1,0) := by decide
end Tracework.Affine
namespace Tracework.CrossLayer
 def encode (p : Fin 3 × Fin 3) : Fin 9 := ⟨p.1.val + 3*p.2.val, by omega⟩
 def decode (r : Fin 9) : Fin 3 × Fin 3 := (⟨r.val % 3, by omega⟩, ⟨r.val / 3, by omega⟩)
 theorem roundtrip : ∀ r, encode (decode r) = r := by decide
 theorem point_roundtrip : ∀ a b : Fin 3, decode (encode (a,b)) = (a,b) := by decide
 def Ball (n r : Nat) (x : Fin 9) := x.val % 3^n = r
 theorem exact_cover (s : Fin 9 → Prop) (x : Fin 9) : (∃ r : Fin 9, s r ∧ Ball 2 r.val x) ↔ s x := by
   constructor
   · rintro ⟨r,hr,h⟩
     have he : x = r := Fin.ext (by simpa [Ball, Nat.mod_eq_of_lt x.isLt] using h)
     exact he ▸ hr
   · intro h; exact ⟨x,h,by simp [Ball, Nat.mod_eq_of_lt x.isLt]⟩
 theorem exact_points (s : Fin 9 → Prop) (x : Fin 9) : s (encode (decode x)) ↔ s x := by rw [roundtrip]
end Tracework.CrossLayer
namespace Tracework.CrossLayer
 def direction (p : Fin 3 × Fin 3) (i : Fin 4) : Fin 3 := if i.val = 0 then p.1 else if i.val = 1 then p.2 else if i.val = 2 then p.1+p.2 else p.1+p.2+p.2
 theorem all_directions (a b : Fin 3) (i : Fin 4) : direction (decode (encode (a,b))) i = direction (a,b) i := by rw [point_roundtrip]
 theorem fiber_exact (i : Fin 4) (v : Fin 3) (a b : Fin 3) : direction (decode (encode (a,b))) i = v ↔ direction (a,b) i = v := by rw [all_directions]
 theorem two_directions : ∀ a b c d : Fin 3, ∀ i j : Fin 4, i ≠ j → direction (a,b) i = direction (c,d) i → direction (a,b) j = direction (c,d) j → a = c ∧ b = d := by decide
end Tracework.CrossLayer

namespace Tracework.CrossLayer
 def hull (s : Fin 9 → Prop) (r : Fin 9) := Affine.Hull (fun p => s (encode p)) (decode r)
 theorem hull_contains (s : Fin 9 → Prop) (r : Fin 9) (h : s r) : hull s r := by
   apply Affine.hull_extensive
   rwa [roundtrip]
 theorem hull_idempotent (s : Fin 9 → Prop) (r : Fin 9) : hull (hull s) r ↔ hull s r := by
   unfold hull
   have he : (fun p => Affine.Hull (fun q => s (encode q)) (decode (encode p))) = Affine.Hull (fun q => s (encode q)) := by
     funext p; rcases p with ⟨a,b⟩; rw [point_roundtrip]
   rw [he]
   exact Affine.hull_idempotent _ _
 theorem hull_not_union : hull (fun r => r = 0 ∨ r = 1) 2 ∧ ¬ ((2 : Fin 9) = 0 ∨ (2 : Fin 9) = 1) := by
   constructor
   · unfold hull
     intro t ht hs
     exact ht (0,0) (1,0) (hs _ (Or.inl rfl)) (hs _ (Or.inr rfl))
   · decide
end Tracework.CrossLayer