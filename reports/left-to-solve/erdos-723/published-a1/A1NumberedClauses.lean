import A1NumberedVariables

namespace LeftToSolveOrder10.A1NumberedVariables
open A1ArchiveHandoff LeftToSolveOrder10.A1ArchiveGates
open Std.Sat Std.Tactic.BVDecide.LRAT Std.Tactic.BVDecide.LRAT.Internal

inductive Atom where
  | fixed (value : Bool)
  | slot (s : Slot)

abbrev Signed := Atom × Bool
abbrev NumberedClause := CNF.Clause (PosFin 1573)

def Atom.value {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) : Atom → Bool
  | .fixed b => b
  | .slot s => bit w s

/-- None is a tautology. False constant literals are dropped, preserving
the variable addresses, signs, and relative order of the other literals. -/
def emit : List Signed → Option NumberedClause
  | [] => some []
  | (.fixed b, sign) :: tail => if b == sign then none else emit tail
  | (.slot s, sign) :: tail => (emit tail).map ((varOfSlot s, sign) :: ·)

theorem value_slot {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) (s : Slot) : (Atom.slot s).value w = bit w s := rfl

def valueClause {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) (l : List Signed) : Bool :=
  l.any fun (a, sign) => a.value w == sign

theorem emit_sat {M : Fin 6 → Fin 19 → Bool} (w : ArchivedClauseWitness M)
    (l : List Signed) (c : NumberedClause)
    (he : emit l = some c) (hs : valueClause w l = true) :
    c.eval (assignment w) = true := by
  induction l generalizing c with
  | nil => simp [valueClause] at hs
  | cons a tail ih =>
    obtain ⟨a,s⟩ := a
    cases a with
    | fixed b =>
      by_cases h : (b == s) = true
      · simp [emit, h] at he
      · have h' := eq_false_of_ne_true h
        exact ih c (by simpa [emit, h'] using he)
          (by simpa [valueClause, Atom.value, h'] using hs)
    | slot a =>
      cases h : emit tail with
      | none => simp [emit, h] at he
      | some t =>
        simp [emit, h] at he
        subst c
        have hv : ((bit w a == s) || valueClause w tail) = true := hs
        change ((assignment w (varOfSlot a) == s) || t.eval (assignment w)) = true
        rw [assignment_at]
        have hv' : (bit w a == s) = true ∨ valueClause w tail = true := by simpa using hv
        rcases hv' with ha | ht
        · simp [ha]
        · simp [ih t h ht]

def threshold (i : Fin 6) (n k : Nat) (hn : n ≤ 19) (hk : k ≤ 6) : Atom :=
  if h0 : k = 0 then .fixed true else
  if hn0 : n = 0 then .fixed false else
  if h5 : n = 19 ∧ k = 5 then .fixed true else
  if h6 : n = 19 ∧ k = 6 then .fixed false else
    .slot (.count i ⟨n-1, by omega⟩ ⟨k-1, by omega⟩ (by
      intro h
      change n - 1 = 18 at h
      change k - 1 < 4
      omega))

theorem threshold_value {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) (i : Fin 6) (n k : Nat) (hn : n ≤ 19) (hk : k ≤ 6) :
    (threshold i n k hn hk).value w = w.count i n k := by
  unfold threshold
  split
  · rename_i h; subst k; exact (w.zeroCount i n).symm
  · rename_i hk0
    split
    · rename_i h; subst n; exact (w.emptyCount i k (by omega)).symm
    · rename_i hn0
      split
      · rename_i h; obtain ⟨rfl,rfl⟩ := h; exact (w.endCount i).1.symm
      · split
        · rename_i h; obtain ⟨rfl,rfl⟩ := h; exact (w.endCount i).2.symm
        · simp only [Atom.value, bit]
          congr 1 <;> omega

/-- These are the four counter implications before constant substitution. -/
def counterClauses (x lo same curr : Atom) : List (List Signed) :=
  [[(same,false),(curr,true)], [(lo,false),(x,false),(curr,true)],
   [(curr,false),(same,true),(x,true)], [(curr,false),(same,true),(lo,true)]]

def countAt (i : Fin 6) (j : Fin 19) (k : Fin 6) : List (List Signed) :=
  counterClauses (.slot (.cell i j))
    (threshold i j.val k.val (by omega) (by omega))
    (threshold i j.val (k.val+1) (by omega) (by omega))
    (threshold i (j.val+1) (k.val+1) (by omega) (by omega))

theorem countAt_sat {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) (i : Fin 6) (j : Fin 19) (k : Fin 6)
    (raw : List Signed) (hraw : raw ∈ countAt i j k)
    (c : NumberedClause) (hc : emit raw = some c) :
    c.eval (assignment w) = true := by
  apply emit_sat w raw c hc
  have hg := w.countStep i j.val (k.val+1) (by omega)
  simp only [indexedBit, j.isLt, ↓reduceDIte, Nat.add_sub_cancel] at hg
  simp only [countAt, counterClauses, List.mem_cons, List.not_mem_nil, or_false] at hraw
  rcases hraw with rfl | rfl | rfl | rfl <;>
    simp only [valueClause, List.any_cons, List.any_nil, Bool.or_false, value_slot, bit, threshold_value] <;>
    cases hx : M i j <;> cases hl : w.count i j.val k.val <;>
    cases ht : w.count i j.val (k.val+1) <;> cases hs : w.count i (j.val+1) (k.val+1) <;>
    simp_all [counterGate]

def lexClauses (l r prev next : Atom) : List (List Signed) :=
  [[(r,false),(l,true),(prev,false)],
   [(r,false),(next,true),(prev,false)], [(l,true),(next,true),(prev,false)]]

theorem lexClauses_sat {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) (l r prev next : Atom)
    (future : Bool)
    (finish : next.value w = future ∨ next.value w = true)
    (hg : lexGate (l.value w) (r.value w) (prev.value w) future = true)
    (raw : List Signed) (hraw : raw ∈ lexClauses l r prev next)
    (c : NumberedClause) (hc : emit raw = some c) :
    c.eval (assignment w) = true := by
  apply emit_sat w raw c hc
  simp only [lexClauses, List.mem_cons, List.not_mem_nil, or_false] at hraw
  rcases hraw with rfl | rfl | rfl <;>
    simp only [valueClause, List.any_cons, List.any_nil, Bool.or_false] <;>
    cases ha : l.value w <;> cases hb : r.value w <;> cases hp : prev.value w <;>
    cases hn : next.value w <;> cases future <;> simp_all [lexGate]

def lexPrefix {m : Nat} (make : Fin m → Slot) (k : Nat) : Atom :=
  if k = 0 then .fixed true
  else if h : k-1 < m then .slot (make ⟨k-1,h⟩)
  else .fixed true

def rowAt (i : Fin 5) (j : Fin 19) : List (List Signed) :=
  lexClauses (.slot (.cell (Fin.castSucc i) j)) (.slot (.cell i.succ j))
    (lexPrefix (.rowLex i) j.val)
    (lexPrefix (.rowLex i) (j.val+1))

def colAt (j : Fin 18) (i : Fin 6) : List (List Signed) :=
  lexClauses (.slot (.cell i (Fin.castSucc j))) (.slot (.cell i j.succ))
    (lexPrefix (.colLex j) i.val)
    (lexPrefix (.colLex j) (i.val+1))

theorem lexPrefix_prev {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) {m : Nat} (make : Fin m → Slot) (b : Nat → Bool)
    (h0 : b 0 = true) (hbit : ∀ i, bit w (make i) = b (i.val+1))
    (k : Nat) (hk : k ≤ m) :
    (lexPrefix make k).value w = b k := by
  unfold lexPrefix
  split
  · rename_i h; subst k; exact h0.symm
  · rename_i h
    rw [dif_pos (by omega : k-1<m)]
    simp only [Atom.value, hbit]
    congr 1
    omega

theorem lexPrefix_next {M : Fin 6 → Fin 19 → Bool}
    (w : ArchivedClauseWitness M) {m : Nat} (make : Fin m → Slot) (b : Nat → Bool)
    (h0 : b 0 = true) (hbit : ∀ i, bit w (make i) = b (i.val+1))
    (k : Nat) :
    (lexPrefix make k).value w = b k ∨
    (lexPrefix make k).value w = true := by
  by_cases h : k ≤ m
  · exact Or.inl (lexPrefix_prev w make b h0 hbit k h)
  · right
    have hn : k ≠ 0 := by omega
    have hf : ¬k-1<m := by omega
    simp [lexPrefix, hn, hf, Atom.value]

theorem rowAt_sat {M : Fin 6 → Fin 19 → Bool} (w : ArchivedClauseWitness M)
    (i : Fin 5) (j : Fin 19) (raw : List Signed) (hraw : raw ∈ rowAt i j)
    (c : NumberedClause) (hc : emit raw = some c) :
    c.eval (assignment w) = true := by
  apply lexClauses_sat w _ _ _ _ (w.rowLex i (j.val+1)) _ _ raw hraw c hc
  · exact lexPrefix_next w (.rowLex i) (w.rowLex i) (w.rowLexStart i) (fun _ => rfl) _
  · rw [lexPrefix_prev w (.rowLex i) (w.rowLex i) (w.rowLexStart i) (fun _ => rfl) _ (by omega)]
    simpa [indexedBit, j.isLt, Atom.value, bit] using w.rowLexStep i j.val j.isLt

theorem colAt_sat {M : Fin 6 → Fin 19 → Bool} (w : ArchivedClauseWitness M)
    (j : Fin 18) (i : Fin 6) (raw : List Signed) (hraw : raw ∈ colAt j i)
    (c : NumberedClause) (hc : emit raw = some c) :
    c.eval (assignment w) = true := by
  apply lexClauses_sat w _ _ _ _ (w.colLex j (i.val+1)) _ _ raw hraw c hc
  · exact lexPrefix_next w (.colLex j) (w.colLex j) (w.colLexStart j) (fun _ => rfl) _
  · rw [lexPrefix_prev w (.colLex j) (w.colLex j) (w.colLexStart j) (fun _ => rfl) _ (by omega)]
    simpa [indexedBit, i.isLt, Atom.value, bit] using w.colLexStep j i.val i.isLt

inductive SchemaClause : NumberedClause → Prop
  | rectangle (i k : Fin 6) (j l : Fin 19) :
      i < k → j < l → SchemaClause (rectangleClause i k j l)
  | count (i : Fin 6) (j : Fin 19) (k : Fin 6) (raw : List Signed) (c : NumberedClause) :
      raw ∈ countAt i j k → emit raw = some c → SchemaClause c
  | row (i : Fin 5) (j : Fin 19) (raw : List Signed) (c : NumberedClause) :
      raw ∈ rowAt i j → emit raw = some c → SchemaClause c
  | col (j : Fin 18) (i : Fin 6) (raw : List Signed) (c : NumberedClause) :
      raw ∈ colAt j i → emit raw = some c → SchemaClause c

theorem schemaClause_sat {M : Fin 6 → Fin 19 → Bool} (w : ArchivedClauseWitness M)
    (c : NumberedClause) (h : SchemaClause c) : c.eval (assignment w) = true := by
  cases h with
  | rectangle i k j l hi hj => exact rectangleClause_sat w i k j l (ne_of_lt hi) (ne_of_lt hj)
  | count i j k raw c hraw hc => exact countAt_sat w i j k raw hraw c hc
  | row i j raw c hraw hc => exact rowAt_sat w i j raw hraw c hc
  | col j i raw c hraw hc => exact colAt_sat w j i raw hraw c hc

theorem schemaFormula_sat {M : Fin 6 → Fin 19 → Bool} (w : ArchivedClauseWitness M)
    (base : CNF (PosFin 1573)) (h : ∀ c ∈ base.clauses, SchemaClause c) :
    base.eval (assignment w) = true := by
  rw [CNF.eval, Array.all_eq_true]
  intro i hi
  exact schemaClause_sat w _ (h _ (Array.mem_iff_getElem.mpr ⟨i, hi, rfl⟩))

#print axioms schemaFormula_sat

#print axioms countAt_sat
#print axioms rowAt_sat
#print axioms colAt_sat

end LeftToSolveOrder10.A1NumberedVariables
