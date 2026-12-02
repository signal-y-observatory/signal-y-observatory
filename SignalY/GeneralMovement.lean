import Lean
namespace Tracework
abbrev Rel (A B : Type) := A → B → Prop
def comp {A B C : Type} (r : Rel A B) (s : Rel B C) : Rel A C := fun a c => ∃ b, r a b ∧ s b c
def rev {A B : Type} (r : Rel A B) : Rel B A := fun b a => r a b
def forward {A B : Type} (r : Rel A B) (p : A → Prop) : B → Prop := fun b => ∃ a, p a ∧ r a b
def residual {A B : Type} (r : Rel A B) (q : B → Prop) : A → Prop := fun a => ∀ b, r a b → q b
theorem adjunction {A B : Type} (r : Rel A B) (p : A → Prop) (q : B → Prop) : (∀ b, forward r p b → q b) ↔ (∀ a, p a → residual r q a) := by
  constructor
  · intro h a ha b hab; exact h b ⟨a, ha, hab⟩
  · intro h b hb; obtain ⟨a, ha, hab⟩ := hb; exact h a ha b hab
theorem assoc {A B C D : Type} (r : Rel A B) (s : Rel B C) (t : Rel C D) (a : A) (d : D) : comp (comp r s) t a d ↔ comp r (comp s t) a d := by
  constructor
  · rintro ⟨c, ⟨b, hab, hbc⟩, hcd⟩; exact ⟨b, hab, c, hbc, hcd⟩
  · rintro ⟨b, hab, c, hbc, hcd⟩; exact ⟨c, ⟨b, hab, hbc⟩, hcd⟩
def Preserves {A B : Type} (r : Rel A B) (f : A → Bool) (g : B → Bool) := ∀ a b, r a b → f a = g b
theorem mismatch_transfer {A B : Type} (r : Rel A B) (f t : A → Bool) (g u : B → Bool) (hf : Preserves r f g) (ht : Preserves r t u) (a : A) (b : B) (hr : r a b) (hm : g b ≠ u b) : f a ≠ t a := by
  intro e; exact hm ((hf a b hr).symm.trans (e.trans (ht a b hr)))
theorem bounded_transfer {A B X : Type} (costA : A → Nat) (costB : B → Nat) (evalA : A → X → Bool) (evalB : B → X → Bool) (target : X → Bool) (n : Nat) (normalize : ∀ a, ∃ b, costB b ≤ costA a ∧ ∀ x, evalA a x = evalB b x) (lower : ∀ b, costB b ≤ n → ∃ x, evalB b x ≠ target x) : ∀ a, costA a ≤ n → ∃ x, evalA a x ≠ target x := by
  intro a ha
  obtain ⟨b, hc, he⟩ := normalize a
  obtain ⟨x, hx⟩ := lower b (Nat.le_trans hc ha)
  exact ⟨x, fun e => hx ((he x).symm.trans e)⟩
end Tracework