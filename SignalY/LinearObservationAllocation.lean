import SignalY.LinearInconsistency

/-! §7.321.5: row spans, scalar rank, and retained observation labels. -/
namespace SignalY.LinearObservationAllocation
open Lean.Grind SignalY.LinearInconsistency
variable {K : Type u} [Field K] {n : Nat}

theorem span_zero (xs : List (Vec K n)) : Span xs zeroVec := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    refine ⟨0, zeroVec, ih, ?_⟩
    funext i
    simp [lin, Semiring.zero_mul, AddCommMonoid.zero_add]

theorem span_closed (xs : List (Vec K n)) (t : K) {x y : Vec K n}
    (hx : Span xs x) (hy : Span xs y) : Span xs (lin t x y) := by
  induction xs generalizing x y with
  | nil =>
    change x = zeroVec at hx
    change y = zeroVec at hy
    subst x
    subst y
    change lin t zeroVec zeroVec = zeroVec
    funext i
    simp [lin, zeroVec, Semiring.mul_zero, Semiring.add_zero]
  | cons v vs ih =>
    obtain ⟨a, x, hx, rfl⟩ := hx
    obtain ⟨b, y, hy, rfl⟩ := hy
    refine ⟨t*a+b, lin t x y, ih hx hy, ?_⟩
    funext i
    simp only [lin]
    grind

theorem span_lift {xs ys : List (Vec K n)}
    (h : ∀ x ∈ xs, Span ys x) {x : Vec K n} (hx : Span xs x) : Span ys x := by
  induction xs generalizing x with
  | nil =>
    change x = zeroVec at hx
    exact hx.symm ▸ span_zero ys
  | cons v vs ih =>
    obtain ⟨a,y,hy,rfl⟩ := hx
    exact span_closed ys a (h v (by simp)) (ih (fun z hz => h z (by simp [hz])) hy)

theorem span_mono {xs ys : List (Vec K n)} (h : ∀ x ∈ xs, x ∈ ys)
    {x : Vec K n} (hx : Span xs x) : Span ys x :=
  span_lift (fun v hv => span_of_column ys (h v hv)) hx

def Blind (rows : List (Vec K n)) (x : Vec K n) : Prop :=
  ∀ r ∈ rows, eval r x = 0

theorem blind_iff_span_annihilator (rows : List (Vec K n)) (x : Vec K n) :
    Blind rows x ↔ ∀ r, Span rows r → eval r x = 0 := by
  constructor
  · intro h r hr
    rw [eval_comm]
    exact span_annihilated x r rows (fun r hm => (eval_comm x r).trans (h r hm)) hr
  · intro h r hr
    exact h r (span_of_column rows hr)

theorem spans_iff_same_blind (xs ys : List (Vec K n)) :
    (∀ r, Span xs r ↔ Span ys r) ↔ ∀ x, Blind xs x ↔ Blind ys x := by
  constructor
  · intro h x
    rw [blind_iff_span_annihilator, blind_iff_span_annihilator]
    exact ⟨fun hx r hr => hx r ((h r).2 hr), fun hy r hr => hy r ((h r).1 hr)⟩
  · intro h r
    have move (a b : List (Vec K n)) (h' : ∀ x, Blind a x → Blind b x)
        (hr : Span b r) : Span a r := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨x, hx, hne⟩ := (linear_inconsistent_iff_certificate a r).1 hn
      have ha : Blind a x := fun y hy => (eval_comm y x).trans (hx y hy)
      exact hne ((eval_comm x r).trans ((blind_iff_span_annihilator b x).1 (h' x ha) r hr))
    exact ⟨move ys xs (fun x => (h x).2), move xs ys (fun x => (h x).1)⟩

theorem faithful_iff_full_span (xs : List (Vec K n)) :
    (∀ x, Blind xs x → x = zeroVec) ↔ ∀ r, Span xs r := by
  constructor
  · intro h r
    apply Classical.byContradiction
    intro hn
    obtain ⟨x, hx, hne⟩ := (linear_inconsistent_iff_certificate xs r).1 hn
    have hz := h x (fun y hy => (eval_comm y x).trans (hx y hy))
    exact hne (by rw [hz, eval_comm, eval_zero])
  · intro h x hx
    funext i
    exact (eval_basis i x).symm.trans ((blind_iff_span_annihilator xs x).1 hx _ (h _))

/-- Replace one of the free rows by a new independent row while keeping every fixed row. -/
theorem exchange (fixed free : List (Vec K n)) (x : Vec K n)
    (hx : Span (free ++ fixed) x) (hn : ¬ Span fixed x) :
    ∃ rest : List (Vec K n), rest.length + 1 = free.length ∧
      ∀ v ∈ free ++ fixed, Span (rest ++ x :: fixed) v := by
  induction free with
  | nil => exact False.elim (hn hx)
  | cons v vs ih =>
    obtain ⟨a,y,hy,hxy⟩ := hx
    by_cases h : a = 0
    · have exy : x = y := by
        rw [hxy, h]
        funext i
        simp [lin, Semiring.zero_mul, AddCommMonoid.zero_add]
      obtain ⟨rest,hlen,hr⟩ := ih (exy ▸ hy)
      refine ⟨v::rest, by simp; omega, ?_⟩
      intro w hw
      have hw' : w = v ∨ w ∈ vs ++ fixed := by simpa using hw
      rcases hw' with rfl | ht
      · exact span_of_column _ (by simp)
      · exact span_mono (fun z hz => by simp [hz]) (hr w ht)
    · refine ⟨vs, by simp, ?_⟩
      intro w hw
      have hw' : w = v ∨ w ∈ vs ++ fixed := by simpa using hw
      have inc : ∀ z ∈ vs ++ fixed, z ∈ vs ++ x :: fixed := by
        intro z hz
        simp only [List.mem_append, List.mem_cons] at *
        exact hz.elim Or.inl (fun h => Or.inr (Or.inr h))
      rcases hw' with rfl | ht
      · have newx : Span (vs ++ x :: fixed) x := span_of_column _ (by simp)
        have yy := span_mono inc hy
        have ey : w = lin a⁻¹ x (lin (-a⁻¹) y zeroVec) := by
          funext i
          have hi := congrFun hxy i
          simp only [lin, zeroVec] at *
          have inv := Field.mul_inv_cancel h
          grind
        rw [ey]
        exact span_closed _ _ newx (span_closed _ _ yy (span_zero _))
      · exact span_of_column _ (inc w ht)

def IndependentAfter (fixed : List (Vec K n)) : List (Vec K n) → Prop
  | [] => True
  | x :: xs => ¬ Span fixed x ∧ IndependentAfter (x :: fixed) xs

theorem independent_length_le (xs fixed free : List (Vec K n))
    (h : IndependentAfter fixed xs)
    (hs : ∀ r ∈ xs, Span (free ++ fixed) r) : xs.length ≤ free.length := by
  induction xs generalizing fixed free with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨rest,hlen,he⟩ := exchange fixed free x (hs x (by simp)) h.1
    have hi := ih (x::fixed) rest h.2 (fun r hr => span_lift he (hs r (by simp [hr])))
    simp only [List.length_cons]
    omega

/-- There is a scalar basis among the offered rows. The sublist keeps complete
row occurrences (such as the source block and local coordinate), not just vectors. -/
theorem select_independent {L : Type w} (row : L → Vec K n)
    (pool : List L) (fixed : List (Vec K n)) :
    ∃ picked : List L, picked.Sublist pool ∧ IndependentAfter fixed (picked.map row) ∧
      ∀ v ∈ pool.map row ++ fixed, Span (picked.map row ++ fixed) v := by
  classical
  induction pool generalizing fixed with
  | nil =>
    exact ⟨[], .slnil, trivial, fun v hv => span_of_column _ hv⟩
  | cons o os ih =>
    by_cases h : Span fixed (row o)
    · obtain ⟨chosen, hsub, hi, hs⟩ := ih fixed
      refine ⟨chosen, hsub.cons o, hi, ?_⟩
      intro v hv
      have hv' : v = row o ∨ v ∈ os.map row ++ fixed := by simpa using hv
      rcases hv' with rfl | ht
      · exact span_mono (fun y hy => List.mem_append.mpr (Or.inr hy)) h
      · exact hs v ht
    · obtain ⟨chosen, hsub, hi, hs⟩ := ih (row o :: fixed)
      refine ⟨o :: chosen, hsub.cons_cons o, ⟨h,hi⟩, ?_⟩
      intro v hv
      have hv' : v ∈ os.map row ++ row o :: fixed := by
        simp only [List.map_cons, List.cons_append, List.mem_append, List.mem_cons] at *
        rcases hv with e | hm | hf
        · exact Or.inr (Or.inl e)
        · exact Or.inl hm
        · exact Or.inr (Or.inr hf)
      apply span_mono _ (hs v hv')
      intro y hy
      simp only [List.map_cons, List.cons_append, List.mem_append, List.mem_cons] at *
      rcases hy with hm | e | hf
      · exact Or.inr (Or.inl hm)
      · exact Or.inl e
      · exact Or.inr (Or.inr hf)

/-- The picked row count is the rank: no spanning scalar list can be shorter.
Each input occurrence also retains a coefficient witness in the picked rows. -/
theorem minimum_scalar_allocation {L : Type w} (row : L → Vec K n) (pool : List L) :
    ∃ picked : List L, picked.Sublist pool ∧ IndependentAfter [] (picked.map row) ∧
      (∀ r, Span (picked.map row) r ↔ Span (pool.map row) r) ∧
      (∀ original ∈ pool, ∃ coeff, columnAction (picked.map row) coeff = row original) ∧
      (∀ alternative : List (Vec K n),
        (∀ r, Span (pool.map row) r → Span alternative r) → picked.length ≤ alternative.length) := by
  obtain ⟨picked, hsub, hi, entail⟩ := select_independent row pool []
  simp only [List.append_nil] at entail
  have eqs (r) : Span (picked.map row) r ↔ Span (pool.map row) r := by
    refine ⟨span_mono ?_, span_lift entail⟩
    intro v hv
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨o,hsub.subset ho,rfl⟩
  refine ⟨picked, hsub, hi, eqs, ?_, ?_⟩
  · intro original hmem
    apply (column_image_iff_span _ _).2
    exact entail _ (List.mem_map.mpr ⟨original,hmem,rfl⟩)
  · intro alt hAlt
    have le := independent_length_le (picked.map row) [] alt hi (by
      intro r hr
      simpa using hAlt r ((eqs r).1 (span_of_column _ hr)))
    simpa using le

/-- An overlapping pair of observation blocks must both be kept, even though
one of their four scalar positions can be discarded from a scalar basis. -/
def blockLeft (x : Bool × Bool × Bool) := (x.1, x.2.1)
def blockRight (x : Bool × Bool × Bool) := (x.2.1, x.2.2)

theorem blocks_cannot_be_allocated_as_scalars :
    (∀ x y, blockLeft x = blockLeft y → blockRight x = blockRight y → x = y) ∧
    (∃ x y, x ≠ y ∧ blockLeft x = blockLeft y) ∧
    (∃ x y, x ≠ y ∧ blockRight x = blockRight y) := by
  refine ⟨?_, ⟨(false,false,false),(false,false,true),by decide,rfl⟩,
    ⟨(false,false,false),(true,false,false),by decide,rfl⟩⟩
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h₁ h₂
  simp [blockLeft, blockRight] at h₁ h₂
  simp [h₁.1, h₁.2, h₂.2]

#print axioms spans_iff_same_blind
#print axioms faithful_iff_full_span
#print axioms minimum_scalar_allocation
#print axioms blocks_cannot_be_allocated_as_scalars

end SignalY.LinearObservationAllocation
