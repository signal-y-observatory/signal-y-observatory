import SignalY.NiemeierPivotOrder
import SignalY.AffineGlueRecovery
namespace SignalY.NiemeierGlue
 def glueBindingCheck : Bool := (List.range 4).all fun i => (List.range 6).all fun j => (entry rows 0 (6*i+j) == SignalY.GlueAB.glue 1 0 i j) && (entry rows 6 (6*i+j) == SignalY.GlueAB.glue 0 1 i j)
 theorem glueBindingCheck_true : glueBindingCheck = true := by decide
 theorem glue_rows_binding (i j : Nat) (hi : i < 4) (hj : j < 6) : entry rows 0 (6*i+j) = SignalY.GlueAB.glue 1 0 i j /\ entry rows 6 (6*i+j) = SignalY.GlueAB.glue 0 1 i j := by
  have h := glueBindingCheck_true
  unfold glueBindingCheck at h
  rw [List.all_eq_true] at h
  have hh := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at hh
  have hhh := hh j (List.mem_range.mpr hj)
  simpa using hhh
#print axioms glue_rows_binding
 def rowSynth (a b : Int) (r : Fin 4 → Fin 6 → Int) (i : Fin 4) (j : Fin 6) : Int := a * entry rows 0 (6*i.val+j.val) + b * entry rows 6 (6*i.val+j.val) + 3*r i j
 theorem rowSynth_binding (a b : Int) (r : Fin 4 → Fin 6 → Int) (i : Fin 4) (j : Fin 6) : rowSynth a b r i j = SignalY.GlueAB.synth a b r i j := by
  have h := glue_rows_binding i.val j.val i.isLt j.isLt
  unfold rowSynth SignalY.GlueAB.synth
  rw [h.1,h.2]
  unfold SignalY.GlueAB.glue
  by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> by_cases h2 : i.val = 2 <;> simp [h0,h1,h2,Int.add_mul,Int.one_mul,Int.zero_mul,Int.mul_zero,← Int.mul_assoc] <;> try rw [Int.mul_comm b 2] <;> omega
#print axioms rowSynth_binding
 theorem rowSynth_independent (a b c d : Int) (r t : Fin 4 → Fin 6 → Int) (hr0 : r 0 0 = 0) (hr1 : r 1 0 = 0) (ht0 : t 0 0 = 0) (ht1 : t 1 0 = 0) (h : forall i j, rowSynth a b r i j = rowSynth c d t i j) : a = c /\ b = d /\ r = t := by
  apply SignalY.GlueAB.independent a b c d r t hr0 hr1 ht0 ht1
  intro i j
  simpa only [rowSynth_binding] using h i j
 theorem rowSynth_recovery (x : Nat → Nat → Int) (h : SignalY.GlueAB.member x) (i : Fin 4) (j : Fin 6) : rowSynth (x 0 0) (x 1 0) (fun u v => (x u.val v.val - SignalY.GlueAB.glue (x 0 0) (x 1 0) u.val v.val)/3) i j = x i.val j.val := by
  rw [rowSynth_binding]
  unfold SignalY.GlueAB.synth
  dsimp only
  have hh := SignalY.GlueAB.full_span x h i.val j.val
  omega
#print axioms rowSynth_independent
#print axioms rowSynth_recovery
 def exactCarrier (x : Fin 4 → Fin 6 → Int) : Prop := Exists fun a : Int => Exists fun b : Int => forall i j, x i j % 3 = SignalY.GlueAB.glue a b i.val j.val % 3
 theorem exactCarrier_synth (x : Fin 4 → Fin 6 → Int) : exactCarrier x ↔ Exists fun a : Int => Exists fun b : Int => Exists fun r : Fin 4 → Fin 6 → Int => forall i j, rowSynth a b r i j = x i j := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,fun i j => (x i j - SignalY.GlueAB.glue a b i.val j.val)/3,?_⟩
    intro i j
    rw [rowSynth_binding]
    unfold SignalY.GlueAB.synth
    dsimp only
    have hh := SignalY.GlueAB.coordinate_recovery (x i j) (SignalY.GlueAB.glue a b i.val j.val) (h i j)
    omega
  · rintro ⟨a,b,r,h⟩
    refine ⟨a,b,?_⟩
    intro i j
    have hh := h i j
    rw [rowSynth_binding] at hh
    unfold SignalY.GlueAB.synth at hh
    omega
#print axioms exactCarrier_synth
 open SignalY.ThreeLatticeSequence SignalY.AffineEuclideanRecovery
 theorem locked_row_recovery {n k : Nat} (cs : List Int) (s : LockedState Nat Int (coefficientRoot cs) (k+n)) (a b : Int) (x : Nat → Nat → Int) (ha : (advance s).relation 0 a) (hb : (advance s).relation 6 b) (h : forall i j, x i j % 3 = SignalY.GlueAB.glue a b i j % 3) : cs[0]? = some a /\ cs[6]? = some b /\ (forall (i : Fin 4) (j : Fin 6), rowSynth a b (fun u v => (x u.val v.val - SignalY.GlueAB.glue a b u.val v.val)/3) i j = x i.val j.val) := by
  have hh := SignalY.GlueAB.affine_coordinate_span cs s a b x ha hb h
  refine ⟨hh.1,hh.2.1,?_⟩
  intro i j
  rw [rowSynth_binding]
  unfold SignalY.GlueAB.synth
  dsimp only
  have hrec := hh.2.2 i.val j.val
  omega
#print axioms locked_row_recovery
 open SignalY.Recovery
 def residueWord : (n : Nat) → (Nat → Int) → Word n
 | 0, _ => ()
 | n+1, x => (⟨(x 0 % 3).toNat, by have h : 0 ≤ x 0 % 3 := Int.emod_nonneg _ (by decide); have h2 : x 0 % 3 < 3 := Int.emod_lt_of_pos _ (by decide); omega⟩, residueWord n (fun j => x (j+1)))
 theorem residueWord_congr (n : Nat) (x y : Nat → Int) (h : forall j, j < n → x j % 3 = y j % 3) : residueWord n x = residueWord n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [residueWord]
    apply Prod.ext
    · apply Fin.ext
      exact congrArg Int.toNat (h 0 (by omega))
    · apply ih
      intro j hj
      exact h (j+1) (by omega)
 theorem residueWord_parent (n k : Nat) (x : Nat → Int) : truncate n k (residueWord (k+n) x) = residueWord n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (_, truncate n k (residueWord (k+n) (fun j => x (j+1)))) = (_, residueWord n (fun j => x (j+1)))
    rw [ih]
    rfl
#print axioms residueWord_congr
#print axioms residueWord_parent
 def flattenGlue (x : Nat → Nat → Int) (j : Nat) : Int := x (j/6) (j%6)
 theorem glue_residue_identity (x : Nat → Nat → Int) (a b : Int) (h : forall i j, x i j % 3 = SignalY.GlueAB.glue a b i j % 3) : residueWord 24 (flattenGlue x) = residueWord 24 (flattenGlue (SignalY.GlueAB.glue a b)) := by
  apply residueWord_congr
  intro j _
  exact h (j/6) (j%6)
 theorem residueWord_encoded_parent (n k : Nat) (x : Nat → Int) : encode (k+n) (residueWord (k+n) x) % 3^n = encode n (residueWord n x) := by
  rw [← connected_parent, residueWord_parent]
#print axioms glue_residue_identity
#print axioms residueWord_encoded_parent
 def glueWordCarrier (w : Word 24) : Prop := Exists fun a : Int => Exists fun b : Int => w = residueWord 24 (flattenGlue (SignalY.GlueAB.glue a b))
 theorem glue_word_admission (x : Nat → Nat → Int) (h : SignalY.GlueAB.member x) : glueWordCarrier (residueWord 24 (flattenGlue x)) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,glue_residue_identity x a b h⟩

#print axioms glue_word_admission
 theorem glue_cylinder_admission (n k : Nat) (he : k+n = 24) (x : Nat → Nat → Int) (h : SignalY.GlueAB.member x) : residueStage n k (fun w => glueWordCarrier (he ▸ w)) (encode n (residueWord n (flattenGlue x))) := by
  unfold residueStage SignalY.CylinderConnection.ResidueImage
  refine ⟨residueWord (k+n) (flattenGlue x), ?_, residueWord_encoded_parent n k (flattenGlue x)⟩
  apply SignalY.RecursiveAffine.extensive
  generalize k+n = m at he ⊢
  subst m
  exact glue_word_admission x h
#print axioms glue_cylinder_admission
 theorem glue_exact_projection (n k : Nat) (he : k+n = 24) (x : Nat → Nat → Int) (h : SignalY.GlueAB.member x) : exactStage n k (fun w => glueWordCarrier (he ▸ w)) (residueWord n (flattenGlue x)) := by
  exact ((cycle n k (fun w => glueWordCarrier (he ▸ w)) (residueWord n (flattenGlue x))).1).mpr (glue_cylinder_admission n k he x h)
#print axioms glue_exact_projection
 theorem glue_third (a b c d : Int) (i j : Nat) : SignalY.GlueAB.glue (2*a-c) (2*b-d) i j = 2*SignalY.GlueAB.glue a b i j - SignalY.GlueAB.glue c d i j := by
  unfold SignalY.GlueAB.glue
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> simp [h0,h1,h2,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc] <;> omega
#print axioms glue_third
 theorem residueWord_coords (n : Nat) (x : Nat → Int) (i : Fin n) : (coords n (residueWord n x) i).val = (x i.val % 3).toNat := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun j => x (j+1)) j
#print axioms residueWord_coords
 theorem residueWord_third (n : Nat) (x y : Nat → Int) : wordThird (residueWord n x) (residueWord n y) = residueWord n (fun j => 2*x j-y j) := by
  rw [← word_coords n (residueWord n (fun j => 2*x j-y j))]
  unfold wordThird
  congr 1
  funext i
  apply Fin.ext
  unfold Tracework.RecursiveGrowth.third
  simp only [Fin.val_sub, Fin.val_add, residueWord_coords]
  have hx := Int.emod_nonneg (x i.val) (by decide : (3:Int) ≠ 0)
  have hy := Int.emod_nonneg (y i.val) (by decide : (3:Int) ≠ 0)
  have hz := Int.emod_nonneg (2*x i.val-y i.val) (by decide : (3:Int) ≠ 0)
  omega
#print axioms residueWord_third
 theorem glue_word_closed : SignalY.RecursiveAffine.Closed glueWordCarrier := by
  intro u v hu hv
  obtain ⟨a,b,rfl⟩ := hu
  obtain ⟨c,d,rfl⟩ := hv
  refine ⟨2*a-c,2*b-d,?_⟩
  rw [residueWord_third]
  apply residueWord_congr
  intro j hj
  unfold flattenGlue
  rw [glue_third]
#print axioms glue_word_closed
 theorem glue_hull_identity : SignalY.RecursiveAffine.Hull glueWordCarrier = glueWordCarrier := by
  funext w
  apply propext
  exact ⟨SignalY.RecursiveAffine.least glueWordCarrier glueWordCarrier glue_word_closed (fun _ h => h) w, SignalY.RecursiveAffine.extensive glueWordCarrier w⟩
#print axioms glue_hull_identity
 theorem nonpivot_row (i j : Nat) (hi : i < 24) (hj : j < 24) (h0 : i ≠ 0) (h6 : i ≠ 6) : entry rows i j = if i = j then 3 else 0 := by
  simp [entry, rows, unit, hi, hj, h0, h6]
#print axioms nonpivot_row
 theorem matrix_row_residue (i j : Nat) (hi : i < 24) (hj : j < 24) (h0 : i ≠ 0) (h6 : i ≠ 6) : entry rows i j % 3 = 0 := by
  rw [nonpivot_row i j hi hj h0 h6]
  split <;> decide
#print axioms matrix_row_residue
 theorem rowSynth_residue (a b : Int) (r : Fin 4 → Fin 6 → Int) (i : Fin 4) (j : Fin 6) : rowSynth a b r i j % 3 = SignalY.GlueAB.glue a b i.val j.val % 3 := by
  rw [rowSynth_binding]
  unfold SignalY.GlueAB.synth
  omega
#print axioms rowSynth_residue
 theorem normalized_span (x : Fin 4 → Fin 6 → Int) (h : exactCarrier x) : ∃ a b : Int, ∃ r : Fin 4 → Fin 6 → Int, r 0 0 = 0 ∧ r 1 0 = 0 ∧ ∀ i j, rowSynth a b r i j = x i j := by
  obtain ⟨a,b,h⟩ := h
  let y : Nat → Nat → Int := fun i j => x (Fin.ofNat 4 i) (Fin.ofNat 6 j)
  have hp : ∀ i j : Nat, i < 4 → j < 6 → y i j % 3 = SignalY.GlueAB.glue a b i j % 3 := by
    intro i j hi hj
    simpa [y, Fin.ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h (⟨i,hi⟩ : Fin 4) (⟨j,hj⟩ : Fin 6)
  have ha := hp 0 0 (by decide) (by decide)
  have hb := hp 1 0 (by decide) (by decide)
  rw [SignalY.GlueAB.pivot_a] at ha
  rw [SignalY.GlueAB.pivot_b] at hb
  refine ⟨y 0 0,y 1 0,fun i j => (x i j - SignalY.GlueAB.glue (y 0 0) (y 1 0) i.val j.val)/3,?_,?_,?_⟩
  · simp [SignalY.GlueAB.pivot_a, y]
  · simp [SignalY.GlueAB.pivot_b, y]
  · intro i j
    rw [rowSynth_binding]
    unfold SignalY.GlueAB.synth
    dsimp only
    have hh := h i j
    have hg : SignalY.GlueAB.glue (y 0 0) (y 1 0) i.val j.val % 3 = SignalY.GlueAB.glue a b i.val j.val % 3 := by
      unfold SignalY.GlueAB.glue
      by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> by_cases h2 : i.val = 2 <;> simp [h0,h1,h2,Int.mul_emod,Int.add_emod,ha,hb]
    have hc := SignalY.GlueAB.coordinate_recovery _ _ (hh.trans hg.symm)
    omega
#print axioms normalized_span
 theorem normalized_carrier_iff (x : Fin 4 → Fin 6 → Int) : exactCarrier x ↔ ∃ a b : Int, ∃ r : Fin 4 → Fin 6 → Int, r 0 0 = 0 ∧ r 1 0 = 0 ∧ ∀ i j, rowSynth a b r i j = x i j := by
  constructor
  · exact normalized_span x
  · rintro ⟨a,b,r,_,_,h⟩
    exact (exactCarrier_synth x).mpr ⟨a,b,r,h⟩
#print axioms normalized_carrier_iff
 def normalizedCoeff (a b : Int) (r : Fin 4 → Fin 6 → Int) (k : Nat) : Int := if k = 0 then a else if k = 6 then b else r (Fin.ofNat 4 (k/6)) (Fin.ofNat 6 (k%6))
 theorem normalizedCoeff_pivots (a b : Int) (r : Fin 4 → Fin 6 → Int) : normalizedCoeff a b r 0 = a ∧ normalizedCoeff a b r 6 = b := by simp [normalizedCoeff]
 theorem normalizedCoeff_other (a b : Int) (r : Fin 4 → Fin 6 → Int) (k : Nat) (h0 : k ≠ 0) (h6 : k ≠ 6) : normalizedCoeff a b r k = r (Fin.ofNat 4 (k/6)) (Fin.ofNat 6 (k%6)) := by simp [normalizedCoeff,h0,h6]
#print axioms normalizedCoeff_pivots
#print axioms normalizedCoeff_other
 theorem normalized_matrix_term (a b : Int) (r : Fin 4 → Fin 6 → Int) (k j : Nat) (hk : k < 24) (hj : j < 24) (h0 : k ≠ 0) (h6 : k ≠ 6) : normalizedCoeff a b r k * entry rows k j = if k = j then 3 * r (Fin.ofNat 4 (k/6)) (Fin.ofNat 6 (k%6)) else 0 := by
  rw [nonpivot_row k j hk hj h0 h6, normalizedCoeff_other a b r k h0 h6]
  split <;> simp [Int.mul_comm]
#print axioms normalized_matrix_term
 theorem normalized_matrix_pivot_terms (a b : Int) (r : Fin 4 → Fin 6 → Int) (j : Nat) : normalizedCoeff a b r 0 * entry rows 0 j + normalizedCoeff a b r 6 * entry rows 6 j = a * entry rows 0 j + b * entry rows 6 j := by
  rw [(normalizedCoeff_pivots a b r).1, (normalizedCoeff_pivots a b r).2]
#print axioms normalized_matrix_pivot_terms
end SignalY.NiemeierGlue