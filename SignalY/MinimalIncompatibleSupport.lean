import SignalY.LinearObservationAllocation

/-! §7.321.6: minimal inconsistent restrictions and the affine dimension bound. -/
namespace SignalY.MinimalIncompatibleSupport
open Lean.Grind SignalY.LinearInconsistency SignalY.LinearObservationAllocation

def Feasible {X : Type u} {L : Type v} (accepts : L → X → Prop) (rows : List L) :=
  ∃ x, ∀ r ∈ rows, accepts r x

/-- Keep original occurrences. Every strictly shorter sublist has a joint witness. -/
theorem minimal_inconsistent_sublist {X : Type u} {L : Type v}
    (accepts : L → X → Prop) (rows : List L) (h : ¬ Feasible accepts rows) :
    ∃ core : List L, core.Sublist rows ∧ ¬ Feasible accepts core ∧
      ∀ sub : List L, sub.Sublist core → sub.length < core.length → Feasible accepts sub := by
  classical
  by_cases cut : ∃ sub : List L, sub.Sublist rows ∧ sub.length < rows.length ∧ ¬ Feasible accepts sub
  · obtain ⟨sub,hsub,hlen,hbad⟩ := cut
    obtain ⟨core,hcore,hinc,hrest⟩ := minimal_inconsistent_sublist accepts sub hbad
    exact ⟨core,hcore.trans hsub,hinc,hrest⟩
  · refine ⟨rows,List.Sublist.refl _,h,?_⟩
    intro sub hsub hlen
    exact Classical.byContradiction (fun hbad => cut ⟨sub,hsub,hlen,hbad⟩)
termination_by rows.length

theorem omitted_witness_violates_only_omission {X : Type u} {L : Type v}
    {accepts : L → X → Prop} {rows : Fin m → L}
    (bad : ¬ ∃ x, ∀ i, accepts (rows i) x)
    (deletion : ∀ i, ∃ x, ∀ j, j ≠ i → accepts (rows j) x) :
    ∀ i, ∃ x, (∀ j, j ≠ i → accepts (rows j) x) ∧ ¬ accepts (rows i) x := by
  intro i
  obtain ⟨x,h⟩ := deletion i
  refine ⟨x,h,fun hi => bad ⟨x,?_⟩⟩
  intro j
  by_cases e : j = i
  · exact e.symm ▸ hi
  · exact h j e

section Field
variable {K : Type u} [Field K] {q : Nat}

def difference (b a : Vec K q) : Vec K q := lin (-1) a b

theorem difference_recovers (b a : Vec K q) :
    lin 1 a (difference b a) = b := by
  funext i
  simp only [difference,lin]
  grind

/-- At each accepted anchor the constraint is exactly a translate of its
homogeneous direction. Empty constraints are allowed. -/
structure AffineConstraint (K : Type u) [Field K] (q : Nat) where
  accepts : Vec K q → Prop
  direction : Vec K q → Prop
  zero : direction zeroVec
  closed : ∀ t {x y}, direction x → direction y → direction (lin t x y)
  translate : ∀ a b, accepts a → (accepts b ↔ direction (difference b a))

theorem span_direction (c : AffineConstraint K q) (rows : List (Vec K q))
    (h : ∀ r ∈ rows, c.direction r) {v : Vec K q} (hv : Span rows v) : c.direction v := by
  induction rows generalizing v with
  | nil =>
    change v = zeroVec at hv
    exact hv.symm ▸ c.zero
  | cons r rs ih =>
    obtain ⟨t,x,hx,rfl⟩ := hv
    exact c.closed t (h r (by simp)) (ih (fun w hw => h w (by simp [hw])) hx)

theorem coordinate_rows_span (v : Vec K q) :
    Span (List.ofFn (basis : Fin q → Vec K q)) v := by
  apply Classical.byContradiction
  intro h
  obtain ⟨r,hr,hv⟩ := (linear_inconsistent_iff_certificate _ v).1 h
  have hz : r = zeroVec := by
    funext i
    have h0 := hr (basis i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [eval_comm,eval_basis] at h0
    exact h0
  exact hv (by rw [hz,eval_comm,eval_zero])

/-- A private subspace separates its designated row from all other rows. -/
private theorem private_independent {m : Nat} (v : Fin m → Vec K q)
    (c : Fin m → AffineConstraint K q)
    (hit : ∀ i, ¬ (c i).direction (v i))
    (miss : ∀ i j, j ≠ i → (c i).direction (v j))
    (todo fixed : List (Fin m)) (hn : todo.Nodup)
    (disj : ∀ i ∈ todo, i ∉ fixed) :
    IndependentAfter (fixed.map v) (todo.map v) := by
  induction todo generalizing fixed with
  | nil => trivial
  | cons i is ih =>
    have hp := List.nodup_cons.mp hn
    change ¬ Span (fixed.map v) (v i) ∧ IndependentAfter ((i :: fixed).map v) (is.map v)
    constructor
    · intro h
      apply hit i
      apply span_direction (c i) _ _ h
      intro w hw
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      exact miss i j (fun he => disj i (by simp) (he ▸ hj))
    · apply ih _ hp.2
      intro j hj hmem
      rcases List.mem_cons.mp hmem with e | hf
      · exact hp.1 (e ▸ hj)
      · exact disj j (by simp [hj]) hf

/-- The omitted anchor is index zero. Its subtraction makes the remaining
private witnesses independent. Both the anchoring and closure are explicit. -/
theorem affine_minimal_dimension_bound {m : Nat}
    (c : Fin (m+1) → AffineConstraint K q)
    (bad : ¬ ∃ x, ∀ i, (c i).accepts x)
    (deletion : ∀ i, ∃ x, ∀ j, j ≠ i → (c j).accepts x) :
    m + 1 ≤ q + 1 := by
  classical
  have cert := omitted_witness_violates_only_omission
    (L := Fin (m+1)) (accepts := fun i => (c i).accepts) (rows := id) bad deletion
  let w (i : Fin (m+1)) := Classical.choose (cert i)
  have hw (i : Fin (m+1)) :
      (∀ j, j ≠ i → (c j).accepts (w i)) ∧ ¬ (c i).accepts (w i) :=
    Classical.choose_spec (cert i)
  let v (i : Fin m) := difference (w i.succ) (w 0)
  have hit (i : Fin m) : ¬ (c i.succ).direction (v i) := by
    intro hv
    exact (hw i.succ).2 (((c i.succ).translate _ _ ((hw 0).1 _ (Fin.succ_ne_zero i))).2 hv)
  have miss (i j : Fin m) (hne : j ≠ i) : (c i.succ).direction (v j) := by
    have ne : i.succ ≠ j.succ := fun e => hne (Fin.succ_inj.mp e).symm
    exact ((c i.succ).translate _ _ ((hw 0).1 _ (Fin.succ_ne_zero i))).1 ((hw j.succ).1 _ ne)
  let ids := List.finRange m
  have hn : ids.Nodup := List.nodup_finRange m
  have hi := private_independent v (fun i => c i.succ) hit miss ids [] hn (by simp)
  have len := independent_length_le (ids.map v) []
    (List.ofFn (basis : Fin q → Vec K q)) hi (by
      intro r _
      simpa using coordinate_rows_span r)
  simp [ids] at len
  omega

theorem affine_inconsistent_has_bounded_core {L : Type v}
    (c : L → AffineConstraint K q) (rows : List L)
    (bad : ¬ Feasible (fun i => (c i).accepts) rows) :
    ∃ core : List L, core.Sublist rows ∧ core.length ≤ q + 1 ∧
      ¬ Feasible (fun i => (c i).accepts) core ∧
      ∀ sub : List L, sub.Sublist core → sub.length < core.length →
        Feasible (fun i => (c i).accepts) sub := by
  obtain ⟨core,hsub,hbad,hmin⟩ := minimal_inconsistent_sublist _ _ bad
  have bounded : core.length ≤ q+1 := by
    cases core with
    | nil => simp
    | cons x xs =>
      let ys := x :: xs
      change ys.length ≤ q + 1
      apply affine_minimal_dimension_bound (fun i => c (ys.get i))
      · rintro ⟨z,hz⟩
        apply hbad
        refine ⟨z,?_⟩
        intro y hy
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
        exact hz i
      · intro i
        have hi : i.val < ys.length := i.isLt
        obtain ⟨z,hz⟩ := hmin (ys.eraseIdx i.val) (List.eraseIdx_sublist _ _) (by
          rw [List.length_eraseIdx, ite_eq_left hi]
          have hp : 0 < ys.length := Nat.zero_lt_of_lt hi
          exact Nat.sub_lt hp (by decide))
        refine ⟨z,?_⟩
        intro j hj
        exact hz _ (List.mem_eraseIdx_iff_getElem.mpr ⟨j.val,j.isLt,
          fun h => hj (Fin.ext h),rfl⟩)
  exact ⟨core,hsub,bounded,hbad,hmin⟩

theorem eval_agrees_on_support {m : Nat} (ell a b : Vec K m)
    (h : ∀ i, ell i ≠ 0 → a i = b i) : eval ell a = eval ell b := by
  induction m with
    | zero => rfl
    | succ m ih =>
      simp only [eval]
      rw [ih (fun i => ell i.succ) (fun i => a i.succ) (fun i => b i.succ) (fun i => h i.succ)]
      by_cases e : ell 0 = 0
      · simp [e,Semiring.zero_mul]
      · rw [h 0 e]

/-- In a scalar system the same separator has full support precisely as
required by every supplied deletion witness. -/
theorem scalar_separator_and_deletion_witnesses {m : Nat}
    (columns : List (Vec K m)) (target : Vec K m)
    (bad : ¬ ∃ a, columnAction columns a = target)
    (deletion : ∀ i : Fin m, ∃ a, ∀ j, j ≠ i → columnAction columns a j = target j) :
    ∃ ell : Vec K m, (∀ col ∈ columns, eval ell col = 0) ∧ eval ell target ≠ 0 ∧
      (∀ i, ell i ≠ 0) ∧
      ∀ i, ∃ a, (∀ j, j ≠ i → columnAction columns a j = target j) ∧
        columnAction columns a i ≠ target i := by
  obtain ⟨ell,hcol,htarget⟩ := (matrix_inconsistent_iff_row columns target).1 bad
  refine ⟨ell,hcol,htarget,?_,?_⟩
  · intro i hz
    obtain ⟨a,ha⟩ := deletion i
    have eq := eval_agrees_on_support ell (columnAction columns a) target (by
      intro j hj
      apply ha
      intro e
      exact hj (e.symm ▸ hz))
    have he := span_annihilated ell (columnAction columns a) columns hcol
      ((column_image_iff_span _ _).1 ⟨a,rfl⟩)
    exact htarget (eq.symm.trans he)
  · intro i
    obtain ⟨a,ha⟩ := deletion i
    refine ⟨a,ha,fun hi => bad ⟨a,?_⟩⟩
    funext j
    by_cases e : j = i
    · exact e.symm ▸ hi
    · exact ha j e

#print axioms minimal_inconsistent_sublist
#print axioms affine_inconsistent_has_bounded_core
#print axioms scalar_separator_and_deletion_witnesses

end Field
end SignalY.MinimalIncompatibleSupport
