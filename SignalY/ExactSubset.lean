import Lean
namespace Growth
universe u v
def image {α : Type u} {β : Type v} (f : α → β) (s : α → Prop) : β → Prop :=
  fun y => ∃ x, s x ∧ f x = y
def meet {α : Type u} (s t : α → Prop) := fun x => s x ∧ t x
def join {α : Type u} (s t : α → Prop) := fun x => s x ∨ t x
theorem join_preserved {α : Type u} {β : Type v} (f : α → β) (s t : α → Prop) :
    image f (join s t) = join (image f s) (image f t) := by
  funext y
  apply propext
  constructor
  · rintro ⟨x, h, e⟩
    exact h.elim (fun hs => Or.inl ⟨x,hs,e⟩) (fun ht => Or.inr ⟨x,ht,e⟩)
  · intro h
    rcases h with ⟨x,hs,e⟩ | ⟨x,ht,e⟩
    · exact ⟨x,Or.inl hs,e⟩
    · exact ⟨x,Or.inr ht,e⟩
theorem meet_preserved {α : Type u} {β : Type v} (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) (s t : α → Prop) :
    image f (meet s t) = meet (image f s) (image f t) := by
  funext y
  apply propext
  constructor
  · rintro ⟨x, h, e⟩
    exact ⟨⟨x,h.1,e⟩,⟨x,h.2,e⟩⟩
  · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    have h := inj a b (ea.trans eb.symm)
    subst b
    exact ⟨a,⟨ha,hb⟩,ea⟩
theorem recover {α : Type u} {β : Type v} (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) (s : α → Prop) (x : α) :
    image f s (f x) ↔ s x := by
  constructor
  · rintro ⟨a,ha,e⟩
    have h := inj a x e
    simpa [h] using ha
  · intro h
    exact ⟨x,h,rfl⟩
def extend (x : Fin 118) : Fin 119 := ⟨x.val, by have h := x.isLt; omega⟩
theorem extend_inj (a b : Fin 118) (h : extend a = extend b) : a = b := by
  apply Fin.ext
  exact congrArg (fun x : Fin 119 => x.val) h
theorem periodic_meet (s t : Fin 118 → Prop) :
    image extend (meet s t) = meet (image extend s) (image extend t) :=
  meet_preserved extend extend_inj s t
theorem periodic_join (s t : Fin 118 → Prop) :
    image extend (join s t) = join (image extend s) (image extend t) :=
  join_preserved extend s t
end Growth

namespace Growth
universe u
def included {α : Type u} (s t : α → Prop) := ∀ x, s x → t x
theorem included_refl {α : Type u} (s : α → Prop) : included s s := fun _ h => h
theorem included_trans {α : Type u} (s t v : α → Prop) (h : included s t) (j : included t v) : included s v := fun x hx => j x (h x hx)
theorem included_antisymm {α : Type u} (s t : α → Prop) (h : included s t) (j : included t s) : s = t := funext (fun x => propext ⟨h x,j x⟩)
theorem meet_lower_left {α : Type u} (s t : α → Prop) : included (meet s t) s := fun _ h => h.1
theorem meet_lower_right {α : Type u} (s t : α → Prop) : included (meet s t) t := fun _ h => h.2
theorem meet_greatest {α : Type u} (s t v : α → Prop) (h : included v s) (j : included v t) : included v (meet s t) := fun x hx => ⟨h x hx,j x hx⟩
theorem join_upper_left {α : Type u} (s t : α → Prop) : included s (join s t) := fun _ h => Or.inl h
theorem join_upper_right {α : Type u} (s t : α → Prop) : included t (join s t) := fun _ h => Or.inr h
theorem join_least {α : Type u} (s t v : α → Prop) (h : included s v) (j : included t v) : included (join s t) v := fun x hx => hx.elim (h x) (j x)
theorem meet_absorb {α : Type u} (s t : α → Prop) : meet s (join s t) = s := by
  funext x; apply propext; exact ⟨fun h => h.1,fun h => ⟨h,Or.inl h⟩⟩
theorem join_absorb {α : Type u} (s t : α → Prop) : join s (meet s t) = s := by
  funext x; apply propext; exact ⟨fun h => h.elim id And.left,Or.inl⟩
theorem meet_distrib {α : Type u} (s t v : α → Prop) : meet s (join t v) = join (meet s t) (meet s v) := by
  funext x; apply propext
  constructor
  · intro h; exact h.2.elim (fun j => Or.inl ⟨h.1,j⟩) (fun j => Or.inr ⟨h.1,j⟩)
  · intro h; exact h.elim (fun j => ⟨j.1,Or.inl j.2⟩) (fun j => ⟨j.1,Or.inr j.2⟩)
theorem join_distrib {α : Type u} (s t v : α → Prop) : join s (meet t v) = meet (join s t) (join s v) := by
  funext x; apply propext
  constructor
  · intro h; exact h.elim (fun j => ⟨Or.inl j,Or.inl j⟩) (fun j => ⟨Or.inr j.1,Or.inr j.2⟩)
  · intro h; exact h.1.elim Or.inl (fun j => h.2.elim Or.inl (fun k => Or.inr ⟨j,k⟩))
theorem bottom_le {α : Type u} (s : α → Prop) : included (fun _ => False) s := fun _ h => False.elim h
theorem le_top {α : Type u} (s : α → Prop) : included s (fun _ => True) := fun _ _ => True.intro
end Growth
