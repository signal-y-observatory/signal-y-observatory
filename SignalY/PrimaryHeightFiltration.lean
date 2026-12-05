import SignalY.PrimarySocleObservation

/-! §7.322.4: the socle height flag and the obstruction to an ambient lift. -/
namespace SignalY.PrimaryHeightFiltration
open SignalY.AffineSections SignalY.PrimarySocleObservation
open scoped SignalY.AffineSections
variable {G : Type u} {D : Type v} [Carrier G] [Carrier D]

def Height (p h : Nat) (x : G) := Socle p x ∧ ∃ y, steps p h y = x

theorem steps_add (p h k : Nat) (x : G) :
    steps p (h+k) x = steps p h (steps p k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (multiple p x)

theorem height_descends (p h k : Nat) {x : G} (le : h ≤ k) (hx : Height p k x) :
    Height p h x := by
  obtain ⟨hs,y,hy⟩ := hx
  refine ⟨hs, steps p (k-h) y, ?_⟩
  rw [← steps_add, show h + (k-h) = k by omega, hy]

theorem map_steps (f : Observation G D) (p h : Nat) (x : G) :
    f.map (steps p h x) = steps p h (f.map x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [steps,ih,map_multiple,steps]

theorem height_preserved (f : Observation G D) (p h : Nat) {x : G}
    (hx : Height p h x) : Height p h (f.map x) := by
  obtain ⟨hs,y,hy⟩ := hx
  refine ⟨?_, f.map y, (map_steps f p h y).symm.trans (congrArg f.map hy)⟩
  change multiple p (f.map x) = Carrier.z
  rw [← map_multiple, show multiple p x = Carrier.z from hs, f.mapZero]

theorem height_reflected (f : Observation G D) (inj : Function.Injective f.map)
    (surj : Function.Surjective f.map) (p h : Nat) {x : G}
    (hx : Height p h (f.map x)) : Height p h x := by
  obtain ⟨hs,y,hy⟩ := hx
  obtain ⟨a,ha⟩ := surj y
  refine ⟨inj ?_, a, inj ?_⟩
  · rw [map_multiple,show multiple p (f.map x) = Carrier.z from hs,f.mapZero]
  · rw [map_steps,ha,hy]

theorem height_iff_of_bijective (f : Observation G D) (inj : Function.Injective f.map)
    (surj : Function.Surjective f.map) (p h : Nat) (x : G) :
    Height p h (f.map x) ↔ Height p h x :=
  ⟨height_reflected f inj surj p h,height_preserved f p h⟩

/-- The coordinate adapted basis: the eligible digits are exactly the coordinates
with a cyclic exponent strictly greater than the depth. -/
theorem mixed_digits_height (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (h : Nat) (d : Fin q → Fin p) :
    letI := productCarrier p q e hp
    Height p h (mixedDigits p q e hp d) ↔ ∀ i, e i < h → (d i).val = 0 := by
  letI := productCarrier p q e hp
  constructor
  · rintro ⟨_,y,hy⟩ i hi
    have he := congrArg (fun x : PrimaryProduct p q e => (x i).val) hy
    change (steps p h y i).val = p^(e i)*(d i).val at he
    rw [product_steps, Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow p hi) _)] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) (by simpa using he.symm)
  · intro hh
    have hs := (mixed_socle_digits p q e hp (mixedDigits p q e hp d)).2
      ⟨d,rfl,by
        intro d' eq
        funext i
        apply Fin.ext
        have h := congrArg (fun x : PrimaryProduct p q e => (x i).val) eq
        change p^(e i)*(d' i).val = p^(e i)*(d i).val at h
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) h⟩
    let y (i : Fin q) : Fin (p^(e i+1)) := if h ≤ e i then
      ⟨p^(e i-h)*(d i).val,by
        have mul := Nat.mul_lt_mul_of_pos_left (d i).isLt (Nat.pow_pos (n := e i-h) hp)
        rw [← Nat.pow_succ] at mul
        apply Nat.lt_of_lt_of_le mul
        exact Nat.pow_le_pow_right hp (by omega)⟩
      else ⟨0,Nat.pow_pos hp⟩
    refine ⟨hs,y,?_⟩
    funext i
    apply Fin.ext
    change (steps p h y i).val = p^(e i)*(d i).val
    rw [product_steps]
    by_cases hi : h ≤ e i
    · have hm : p^(e i)*(d i).val < p^(e i+1) := by
        rw [Nat.pow_succ]
        exact Nat.mul_lt_mul_of_pos_left (d i).isLt (Nat.pow_pos hp)
      simp only [y,ite_eq_left hi]
      rw [← Nat.mul_assoc,← Nat.pow_add,show h+(e i-h)=e i by omega,Nat.mod_eq_of_lt hm]
    · have hd := hh i (by omega)
      simp [y,hi,hd]

theorem mixed_height_digits_unique (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (h : Nat) (x : PrimaryProduct p q e) :
    letI := productCarrier p q e hp
    Height p h x ↔ ∃ d, mixedDigits p q e hp d = x ∧
      (∀ i, e i < h → (d i).val = 0) ∧
      ∀ d', mixedDigits p q e hp d' = x → d' = d := by
  letI := productCarrier p q e hp
  constructor
  · intro hx
    obtain ⟨d,he,unique⟩ := (mixed_socle_digits p q e hp x).1 hx.1
    exact ⟨d,he,(mixed_digits_height p q e hp h d).1 (he.symm ▸ hx),unique⟩
  · rintro ⟨d,rfl,hs,_⟩
    exact (mixed_digits_height p q e hp h d).2 hs

theorem different_heights_obstruct_lift (p h : Nat) (x y : G)
    (hxy : ¬ (Height p h x ↔ Height p h y)) :
    ¬ ∃ f : Observation G G, Function.Injective f.map ∧ Function.Surjective f.map ∧ f.map x = y := by
  rintro ⟨f,inj,surj,rfl⟩
  exact hxy (height_iff_of_bijective f inj surj p h x).symm

def unequalDepth (i : Fin 2) : Nat := i.val
def terminalUnit (j i : Fin 2) : Fin 2 := if i = j then 1 else 0

theorem no_socle_swap_in_z2_z4 :
    letI := productCarrier 2 2 unequalDepth (by decide)
    ¬ ∃ f : Observation (PrimaryProduct 2 2 unequalDepth) (PrimaryProduct 2 2 unequalDepth),
      Function.Injective f.map ∧ Function.Surjective f.map ∧
      f.map (mixedDigits 2 2 unequalDepth (by decide) (terminalUnit 0)) =
        mixedDigits 2 2 unequalDepth (by decide) (terminalUnit 1) := by
  letI := productCarrier 2 2 unequalDepth (by decide)
  apply different_heights_obstruct_lift 2 1
  intro eq
  have deep : Height 2 1 (mixedDigits 2 2 unequalDepth (by decide) (terminalUnit 1)) := by
    apply (mixed_digits_height 2 2 unequalDepth (by decide) 1 _).2
    intro i hi
    have h : i = 0 := Fin.ext (by simpa [unequalDepth] using Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
    subst i
    decide
  have fail := (mixed_digits_height 2 2 unequalDepth (by decide) 1 _).1 (eq.mpr deep) 0 (by decide)
  exact (by decide : (terminalUnit 0 0).val ≠ 0) fail

#print axioms height_iff_of_bijective
#print axioms mixed_height_digits_unique
#print axioms different_heights_obstruct_lift
#print axioms no_socle_swap_in_z2_z4

end SignalY.PrimaryHeightFiltration
