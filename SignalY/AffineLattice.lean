import SignalY.RecursiveAffine
namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine
 def Meet {n : Nat} (s t : Word n -> Prop) := fun x => And (s x) (t x)
 def Join {n : Nat} (s t : Word n -> Prop) := Hull (fun x => Or (s x) (t x))
 theorem meet_closed {n : Nat} (s t : Word n -> Prop) (hs : Closed s) (ht : Closed t) : Closed (Meet s t) := by
  intro a b ha hb
  exact And.intro (hs a b ha.1 hb.1) (ht a b ha.2 hb.2)
 theorem meet_greatest {n : Nat} (s t u : Word n -> Prop) (hs : forall x, u x -> s x) (ht : forall x, u x -> t x) : forall x, u x -> Meet s t x := fun x h => And.intro (hs x h) (ht x h)
 theorem join_closed {n : Nat} (s t : Word n -> Prop) : Closed (Join s t) := closed _
 theorem join_left {n : Nat} (s t : Word n -> Prop) (x : Word n) (h : s x) : Join s t x := extensive _ x (Or.inl h)
 theorem join_right {n : Nat} (s t : Word n -> Prop) (x : Word n) (h : t x) : Join s t x := extensive _ x (Or.inr h)
 theorem join_least {n : Nat} (s t u : Word n -> Prop) (hu : Closed u) (hs : forall x, s x -> u x) (ht : forall x, t x -> u x) : forall x, Join s t x -> u x := least _ u hu (fun x h => Or.elim h (hs x) (ht x))
end SignalY.AffineLattice
namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine
 def Included {n : Nat} (s t : Word n -> Prop) : Prop := forall x, s x -> t x
 theorem included_refl {n : Nat} (s : Word n -> Prop) : Included s s := fun _ h => h
 theorem included_trans {n : Nat} (s t u : Word n -> Prop) (h : Included s t) (g : Included t u) : Included s u := fun x hx => g x (h x hx)
 theorem included_antisymm {n : Nat} (s t : Word n -> Prop) (h : Included s t) (g : Included t s) : s = t := by
  funext x
  exact propext (Iff.intro (h x) (g x))
 theorem hull_monotone {n : Nat} (s t : Word n -> Prop) (h : Included s t) : Included (Hull s) (Hull t) :=
  least s (Hull t) (closed t) (fun x hx => extensive t x (h x hx))
 theorem family_meet_closed {n : Nat} {I : Type} (s : I -> Word n -> Prop) (h : forall i, Closed (s i)) : Closed (fun x => forall i, s i x) := by
  intro a b ha hb i
  exact h i a b (ha i) (hb i)
 theorem family_join_least {n : Nat} {I : Type} (s : I -> Word n -> Prop) (t : Word n -> Prop) (ht : Closed t) (h : forall i, Included (s i) t) : Included (Hull (fun x => Exists (fun i => s i x))) t := by
  apply least _ t ht
  rintro x ⟨i,hi⟩
  exact h i x hi
end SignalY.AffineLattice

namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine
 theorem family_meet_lower {n : Nat} {I : Type} (s : I -> Word n -> Prop) (i : I) : Included (fun x => forall j, s j x) (s i) := fun _ h => h i
 theorem family_meet_greatest {n : Nat} {I : Type} (s : I -> Word n -> Prop) (t : Word n -> Prop) (h : forall i, Included t (s i)) : Included t (fun x => forall i, s i x) := fun x hx i => h i x hx
 theorem family_join_upper {n : Nat} {I : Type} (s : I -> Word n -> Prop) (i : I) : Included (s i) (Hull (fun x => Exists (fun j => s j x))) := fun x hx => extensive _ x (Exists.intro i hx)
 theorem family_join_closed {n : Nat} {I : Type} (s : I -> Word n -> Prop) : Closed (Hull (fun x => Exists (fun i => s i x))) := closed _
 theorem meet_absorb {n : Nat} (s t : Word n -> Prop) : Meet s (Join s t) = s := by
  apply included_antisymm
  . exact fun _ h => h.1
  . exact fun x h => And.intro h (join_left s t x h)
 theorem join_absorb {n : Nat} (s t : Word n -> Prop) (hs : Closed s) : Join s (Meet s t) = s := by
  apply included_antisymm
  . exact join_least s (Meet s t) s hs (fun _ h => h) (fun _ h => h.1)
  . exact join_left s (Meet s t)
end SignalY.AffineLattice

namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine Tracework.RecursiveGrowth
 def Translated {n : Nat} (s : Word n -> Prop) (o : Space n) (v : Space n) : Prop := s (word n (fun i => o i + v i))
 theorem translated_zero {n : Nat} (s : Word n -> Prop) (o : Space n) (ho : s (word n o)) : Translated s o (fun _ => 0) := by
  unfold Translated
  have h : (fun i => o i + 0) = o := by
    funext i
    exact (show forall a : Fin 3, a + 0 = a from by decide) (o i)
  rw [h]
  exact ho
end SignalY.AffineLattice

namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine Tracework.RecursiveGrowth
 theorem translated_third {n : Nat} (s : Word n -> Prop) (o a b : Space n) (hs : Closed s) (ha : Translated s o a) (hb : Translated s o b) : Translated s o (third a b) := by
  unfold Translated at *
  have h := hs _ _ ha hb
  unfold wordThird at h
  rw [coords_word, coords_word] at h
  have eq : third (fun i => o i + a i) (fun i => o i + b i) = (fun i => o i + third a b i) := by
    funext i
    exact (show forall x y z : Fin 3, (x+y)+(x+y)-(x+z)=x+(y+y-z) from by decide) (o i) (a i) (b i)
  rw [eq] at h
  exact h
 theorem translated_neg {n : Nat} (s : Word n -> Prop) (o a : Space n) (hs : Closed s) (ho : s (word n o)) (ha : Translated s o a) : Translated s o (fun i => 0-a i) := by
  have h := translated_third s o (fun _ => 0) a hs (translated_zero s o ho) ha
  exact h
 theorem translated_add {n : Nat} (s : Word n -> Prop) (o a b : Space n) (hs : Closed s) (ho : s (word n o)) (ha : Translated s o a) (hb : Translated s o b) : Translated s o (fun i => a i+b i) := by
  have h := translated_third s o (fun i => 0-a i) (fun i => 0-b i) hs (translated_neg s o a hs ho ha) (translated_neg s o b hs ho hb)
  have eq : third (fun i => 0-a i) (fun i => 0-b i) = (fun i => a i+b i) := by
    funext i
    exact (show forall x y : Fin 3, (0-x)+(0-x)-(0-y)=x+y from by decide) (a i) (b i)
  rw [eq] at h
  exact h
end SignalY.AffineLattice

namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine Tracework.RecursiveGrowth
 theorem translated_scalar {n : Nat} (s : Word n -> Prop) (o a : Space n) (hs : Closed s) (ho : s (word n o)) (ha : Translated s o a) (c : Fin 3) : Translated s o (fun i => c * a i) := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := (show forall x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 from by decide) c
  rcases hc with rfl | rfl | rfl
  · have e : (fun i => (0 : Fin 3) * a i) = (fun _ => 0) := by
      funext i
      exact (show forall x : Fin 3, 0*x=0 from by decide) (a i)
    rw [e]
    exact translated_zero s o ho
  · have e : (fun i => (1 : Fin 3) * a i) = a := by
      funext i
      exact (show forall x : Fin 3, 1*x=x from by decide) (a i)
    rw [e]
    exact ha
  · have e : (fun i => (2 : Fin 3) * a i) = (fun i => 0-a i) := by
      funext i
      exact (show forall x : Fin 3, 2*x=0-x from by decide) (a i)
    rw [e]
    exact translated_neg s o a hs ho ha
end SignalY.AffineLattice

namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine Tracework.RecursiveGrowth
 theorem translated_characterization {n : Nat} (s : Word n -> Prop) (o : Space n) (ho : s (word n o)) :
  Closed s ↔
  (∀ a b : Space n, Translated s o a → Translated s o b → Translated s o (fun i => a i+b i)) ∧
  (∀ (a : Space n) (c : Fin 3), Translated s o a → Translated s o (fun i => c*a i)) := by
  constructor
  · intro hs
    exact ⟨fun a b ha hb => translated_add s o a b hs ho ha hb, fun a c ha => translated_scalar s o a hs ho ha c⟩
  · rintro ⟨hadd,hscalar⟩ x y hx hy
    let a : Space n := fun i => coords n x i-o i
    let b : Space n := fun i => coords n y i-o i
    have ea : (fun i => o i+a i) = coords n x := by
      funext i
      exact (show forall p q : Fin 3, p+(q-p)=q from by decide) (o i) (coords n x i)
    have eb : (fun i => o i+b i) = coords n y := by
      funext i
      exact (show forall p q : Fin 3, p+(q-p)=q from by decide) (o i) (coords n y i)
    have ha : Translated s o a := by
      unfold Translated
      rw [ea, word_coords]
      exact hx
    have hb : Translated s o b := by
      unfold Translated
      rw [eb, word_coords]
      exact hy
    have h := hadd _ _ (hscalar a 2 ha) (hscalar b 2 hb)
    unfold Translated at h
    unfold wordThird
    have e : (fun i => o i + (2*a i+2*b i)) = third (coords n x) (coords n y) := by
      funext i
      exact (show forall p q r : Fin 3, p+(2*(q-p)+2*(r-p))=q+q-r from by decide) (o i) (coords n x i) (coords n y i)
    rw [e] at h
    exact h
end SignalY.AffineLattice

namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine
 def Saturate {n : Nat} (s : Word n -> Prop) (x : Word n) : Prop :=
  s x ∨ ∃ a b, s a ∧ s b ∧ wordThird a b = x
 theorem saturate_extensive {n : Nat} (s : Word n -> Prop) : Included s (Saturate s) := fun _ h => Or.inl h
 theorem saturate_sound {n : Nat} (s t : Word n -> Prop) (ht : Closed t) (h : Included s t) : Included (Saturate s) t := by
  intro x hx
  rcases hx with hx | ⟨a,b,ha,hb,e⟩
  · exact h x hx
  · rw [← e]
    exact ht a b (h a ha) (h b hb)
 theorem saturate_fixed_closed {n : Nat} (s : Word n -> Prop) (h : Included (Saturate s) s) : Closed s := by
  intro a b ha hb
  exact h _ (Or.inr ⟨a,b,ha,hb,rfl⟩)
 def Iterate {n : Nat} (s : Word n -> Prop) : Nat -> Word n -> Prop
 | 0 => s
 | k+1 => Saturate (Iterate s k)
 theorem iterate_sound {n : Nat} (s : Word n -> Prop) (k : Nat) : Included (Iterate s k) (Hull s) := by
  induction k with
  | zero => exact extensive s
  | succ k ih => exact saturate_sound _ _ (closed s) ih
 theorem iterate_extensive {n : Nat} (s : Word n -> Prop) (k : Nat) : Included s (Iterate s k) := by
  induction k with
  | zero => exact included_refl s
  | succ k ih => exact included_trans _ _ _ ih (saturate_extensive _)
 theorem iterate_fixed_hull {n : Nat} (s : Word n -> Prop) (k : Nat) (h : Included (Saturate (Iterate s k)) (Iterate s k)) : Iterate s k = Hull s := by
  apply included_antisymm
  · exact iterate_sound s k
  · exact least s _ (saturate_fixed_closed _ h) (iterate_extensive s k)
end SignalY.AffineLattice

namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine
 theorem iterate_step {n : Nat} (s : Word n -> Prop) (k : Nat) : Included (Iterate s k) (Iterate s (k+1)) := saturate_extensive _
 theorem iterate_stable_next {n : Nat} (s : Word n -> Prop) (k : Nat) (h : Included (Saturate (Iterate s k)) (Iterate s k)) : Iterate s (k+1) = Iterate s k := by
  apply included_antisymm
  · exact h
  · exact iterate_step s k
 theorem hull_fixed {n : Nat} (s : Word n -> Prop) : Saturate (Hull s) = Hull s := by
  apply included_antisymm
  · exact saturate_sound _ _ (closed s) (included_refl _)
  · exact saturate_extensive _
end SignalY.AffineLattice

namespace SignalY.AffineLattice
open SignalY.Recovery SignalY.RecursiveAffine
 def CarrierIndex {n : Nat} (w : Word n) : Fin (3^n) := ⟨encode n w, bounded n w⟩
 theorem carrier_index_injective {n : Nat} (a b : Word n) (h : CarrierIndex a = CarrierIndex b) : a = b := by
  have e : encode n a = encode n b := congrArg Fin.val h
  calc
   a = decode n (encode n a) := (recover n a).symm
   _ = decode n (encode n b) := congrArg (decode n) e
   _ = b := recover n b
 theorem carrier_index_surjective {n : Nat} (i : Fin (3^n)) : ∃ w : Word n, CarrierIndex w = i := by
  refine ⟨decode n i.val, ?_⟩
  apply Fin.ext
  exact reconstruct n i.val i.isLt
end SignalY.AffineLattice

