import Lean
namespace Tracework.AffineGrowth
 abbrev F := Fin 3
 abbrev P := F × F
 abbrev Q := P × F
 def third (a b : P) : P := (a.1+a.1-b.1,a.2+a.2-b.2)
 def third3 (a b : Q) : Q := (third a.1 b.1,a.2+a.2-b.2)
 def project (x : Q) : P := x.1
 def embed (x : P) : Q := (x,0)
 theorem project_third (a b : Q) : project (third3 a b) = third (project a) (project b) := rfl
 theorem embed_third (a b : P) : embed (third a b) = third3 (embed a) (embed b) := by unfold embed third3; congr 1
 def Closed (s : P → Prop) := ∀ a b, s a → s b → s (third a b)
 def Closed3 (s : Q → Prop) := ∀ a b, s a → s b → s (third3 a b)
 theorem lift_closed (s : P → Prop) (h : Closed s) : Closed3 (fun x => s (project x)) := fun a b ha hb => h (project a) (project b) ha hb
 theorem image_closed (s : Q → Prop) (h : Closed3 s) : Closed (fun p => ∃ x, s x ∧ project x = p) := by
   intro a b ha hb
   obtain ⟨x,hx,ex⟩ := ha
   obtain ⟨y,hy,ey⟩ := hb
   exact ⟨third3 x y,h x y hx hy,by rw [project_third,ex,ey]⟩
end Tracework.AffineGrowth
namespace Tracework.AffineGrowth
 def Hull (s : P → Prop) (x : P) := ∀ t : P → Prop, Closed t → (∀ y, s y → t y) → t x
 def Hull3 (s : Q → Prop) (x : Q) := ∀ t : Q → Prop, Closed3 t → (∀ y, s y → t y) → t x
 def Image (s : Q → Prop) (p : P) := ∃ x, s x ∧ project x = p
 theorem hull_projection (s : Q → Prop) (p : P) : Image (Hull3 s) p ↔ Hull (Image s) p := by
   constructor
   · rintro ⟨x,hx,he⟩ t ht hs
     have h := hx (fun y => t (project y)) (lift_closed t ht) (fun y hy => hs _ ⟨y,hy,rfl⟩)
     exact he ▸ h
   · intro h
     apply h (Image (Hull3 s))
     · apply image_closed
       intro a b ha hb t ht hs
       exact ht a b (ha t ht hs) (hb t ht hs)
     · rintro y ⟨x,hx,he⟩
       exact ⟨x,fun t _ hs => hs x hx,he⟩
end Tracework.AffineGrowth