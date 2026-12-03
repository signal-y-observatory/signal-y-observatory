import SignalY.CylinderConnection
namespace SignalY.AffineStageGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineProjection SignalY.CylinderConnection

theorem saturate_projection (n k : Nat) (s : Word (k+n) → Prop) (p : Word n) :
    Image n k (Saturate s) p ↔ Saturate (Image n k s) p := by
  constructor
  · rintro ⟨w, hw, he⟩
    rcases hw with hw | ⟨a,b,ha,hb,hab⟩
    · exact Or.inl ⟨w,hw,he⟩
    · exact Or.inr ⟨truncate n k a,truncate n k b,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,by rw [← affine_parent,hab,he]⟩
  · rintro (hp | ⟨a,b,ha,hb,hab⟩)
    · obtain ⟨w,hw,he⟩ := hp
      exact ⟨w,Or.inl hw,he⟩
    · obtain ⟨x,hx,ex⟩ := ha
      obtain ⟨y,hy,ey⟩ := hb
      exact ⟨wordThird x y,Or.inr ⟨x,y,hx,hy,rfl⟩,by rw [affine_parent,ex,ey,hab]⟩

theorem iterate_projection (n k : Nat) (s : Word (k+n) → Prop) (t : Nat) (p : Word n) :
    Image n k (Iterate s t) p ↔ Iterate (Image n k s) t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    change Image n k (Saturate (Iterate s t)) p ↔ Saturate (Iterate (Image n k s) t) p
    rw [saturate_projection]
    have e : Image n k (Iterate s t) = Iterate (Image n k s) t := funext (fun q => propext (ih q))
    rw [e]

theorem iterate_residue (n k : Nat) (s : Word (k+n) → Prop) (t : Nat) (p : Word n) :
    ResidueImage n k (Iterate s t) (encode n p) ↔ Iterate (Image n k s) t p :=
  (image_residue n k (Iterate s t) p).symm.trans (iterate_projection n k s t p)

#print axioms saturate_projection
#print axioms iterate_projection
#print axioms iterate_residue
end SignalY.AffineStageGrowth

namespace SignalY.AffineStageGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineProjection SignalY.CylinderConnection
theorem iterate_mono_time {n : Nat} (s : Word n → Prop) (a b : Nat) (h : a ≤ b) :
    Included (Iterate s a) (Iterate s b) := by
  induction b with
  | zero => have e : a = 0 := by omega
            subst a
            exact included_refl _
  | succ b ih =>
    by_cases e : a = b+1
    · subst a
      exact included_refl _
    · exact included_trans _ _ _ (ih (by omega)) (iterate_step s b)

theorem iterate_hull_persistent {n : Nat} (s : Word n → Prop) (a b : Nat)
    (h : a ≤ b) (ha : Iterate s a = Hull s) : Iterate s b = Hull s := by
  apply included_antisymm
  · exact iterate_sound s b
  · rw [← ha]
    exact iterate_mono_time s a b h

theorem iterate_hull_projected {n k : Nat} (s : Word (k+n) → Prop) (t : Nat)
    (h : Iterate s t = Hull s) : Iterate (Image n k s) t = Hull (Image n k s) := by
  funext p
  apply propext
  exact (iterate_projection n k s t p).symm.trans (by rw [h]; exact hull_projection n k s p)

#print axioms iterate_mono_time
#print axioms iterate_hull_persistent
#print axioms iterate_hull_projected
end SignalY.AffineStageGrowth

namespace SignalY.AffineStageGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice
private theorem count_growth {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem count_growth_strict {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true)
    (w : α) (hw : w ∈ l) (hp : p w = false) (hq : q w = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => simp at hw
  | cons a l ih =>
    simp only [List.mem_cons] at hw
    simp only [List.countP_cons]
    rcases hw with rfl | hw
    · simp [hp,hq]
      have hm := count_growth l p q h
      omega
    · have ht := ih hw
      cases ha : p a <;> cases hb : q a <;> simp_all <;> omega

#print axioms count_growth
#print axioms count_growth_strict
end SignalY.AffineStageGrowth

namespace SignalY.AffineStageGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice
noncomputable def stageCount {n : Nat} (s : Word n → Prop) (t : Nat) : Nat :=
  (List.finRange (3^n)).countP (fun i => @decide (Iterate s t (decode n i.val)) (Classical.propDecidable _))

theorem stageCount_bound {n : Nat} (s : Word n → Prop) (t : Nat) :
    stageCount s t ≤ 3^n := by
  unfold stageCount
  simpa using (List.countP_le_length (l := List.finRange (3^n)) (p := fun i => @decide (Iterate s t (decode n i.val)) (Classical.propDecidable _)))

theorem stageCount_strict {n : Nat} (s : Word n → Prop) (t : Nat)
    (h : Iterate s t ≠ Hull s) : stageCount s t < stageCount s (t+1) := by
  classical
  have hn : ¬ Included (Saturate (Iterate s t)) (Iterate s t) := fun hh => h (iterate_fixed_hull s t hh)
  have hw : ∃ w, Iterate s (t+1) w ∧ ¬ Iterate s t w := by
    apply Classical.byContradiction; intro he
    apply hn
    intro w hw
    apply Classical.byContradiction; intro hnw
    exact he ⟨w,hw,hnw⟩
  obtain ⟨w,hw,hnw⟩ := hw
  unfold stageCount
  refine count_growth_strict _ _ _ ?_ (CarrierIndex w) ?_ ?_ ?_
  · intro i hi
    exact decide_eq_true (iterate_step s t _ (of_decide_eq_true hi))
  · simp
  · change decide (Iterate s t (decode n (encode n w))) = false
    rw [recover]
    exact decide_eq_false hnw
  · change decide (Iterate s (t+1) (decode n (encode n w))) = true
    rw [recover]
    exact decide_eq_true hw

theorem iterate_finite_bound {n : Nat} (s : Word n → Prop) :
    Iterate s (3^n) = Hull s := by
  classical
  apply Classical.byContradiction; intro h
  have hl : ∀ t, t ≤ 3^n → t ≤ stageCount s t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      have hn : Iterate s t ≠ Hull s := fun e => h (iterate_hull_persistent s t (3^n) (by omega) e)
      have hs := stageCount_strict s t hn
      have hp := ih (by omega)
      omega
  have hc := hl (3^n) (by omega)
  have hs := stageCount_strict s (3^n) h
  have hb := stageCount_bound s (3^n+1)
  omega
#print axioms stageCount_bound
#print axioms stageCount_strict
#print axioms iterate_finite_bound
end SignalY.AffineStageGrowth

namespace SignalY.AffineStageGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice
noncomputable def hullCount {n : Nat} (s : Word n → Prop) : Nat :=
  (List.finRange (3^n)).countP (fun i => @decide (Hull s (decode n i.val)) (Classical.propDecidable _))

theorem stageCount_hull_bound {n : Nat} (s : Word n → Prop) (t : Nat) :
    stageCount s t ≤ hullCount s := by
  classical
  unfold stageCount hullCount
  apply count_growth
  intro i hi
  exact decide_eq_true (iterate_sound s t _ (of_decide_eq_true hi))

theorem iterate_relative_bound {n : Nat} (s : Word n → Prop) :
    Iterate s (hullCount s - stageCount s 0) = Hull s := by
  classical
  let b := hullCount s - stageCount s 0
  change Iterate s b = Hull s
  apply Classical.byContradiction
  intro h
  have hl : ∀ t, t ≤ b → stageCount s 0 + t ≤ stageCount s t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      have hn : Iterate s t ≠ Hull s := fun e => h (iterate_hull_persistent s t b (by omega) e)
      have hs := stageCount_strict s t hn
      have hp := ih (by omega)
      omega
  have hc := hl b (by omega)
  have hs := stageCount_strict s b h
  have hb := stageCount_hull_bound s (b+1)
  have hz := stageCount_hull_bound s 0
  dsimp [b] at hc hs hb
  omega
#print axioms stageCount_hull_bound
#print axioms iterate_relative_bound
end SignalY.AffineStageGrowth
