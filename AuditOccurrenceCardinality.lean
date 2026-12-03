import AuditOccurrenceSupport
namespace SignalY.Audit.Occurrence

theorem residue_zero_step (a r : Int) (j : Nat) (hr : r%3=0) :
    residue a r j=residue a r 0 := by
  rw [residue_reduce a r j]
  rw [residue_collision]
  have h : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases h with e|e|e <;> simp [e] <;> omega

theorem residue_short_distinct (a r : Int) (n : Nat) (hn : n≤3)
    (hr : r%3≠0) : (residues a r n).Nodup := by
  unfold residues
  have aux : ∀ (xs : List Nat), xs.Nodup →
      (∀ j ∈ xs, j<3) → (xs.map (residue a r)).Nodup := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hd hb
      have hh := List.nodup_cons.mp hd
      apply List.nodup_cons.mpr
      constructor
      · intro hm
        obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
        have hx := hb x (by simp)
        have hyb := hb y (by simp [hy])
        have eq := (residue_unit_collision a r y x hr).mp he
        rw [Nat.mod_eq_of_lt hyb,Nat.mod_eq_of_lt hx] at eq
        subst y
        exact hh.1 hy
      · exact ih hh.2 (fun j hj => hb j (by simp [hj]))
  exact aux _ List.nodup_range (fun j hj => by have := List.mem_range.mp hj; omega)

def supportSize (a r : Int) (n : Nat) : Nat :=
  if n=0 then 0 else if r%3=0 then 1 else min n 3

def supportRep (a r : Int) (n : Nat) : List Int :=
  residues a r (supportSize a r n)

theorem support_rep_length (a r : Int) (n : Nat) :
    (supportRep a r n).length=supportSize a r n := by
  exact residues_length _ _ _

theorem support_rep_distinct (a r : Int) (n : Nat) :
    (supportRep a r n).Nodup := by
  unfold supportRep supportSize
  by_cases hn : n=0
  · simp [hn,residues]
  · by_cases hr : r%3=0
    · simp [hn,hr,residues,List.range_succ]
    · simp only [if_neg hn,if_neg hr]
      exact residue_short_distinct a r _ (by omega) hr

theorem support_rep_exact (a r : Int) (n : Nat) (x : Int) :
    x ∈ supportRep a r n ↔ x ∈ residues a r n := by
  unfold supportRep supportSize
  by_cases hn : n=0
  · simp [hn]
  · by_cases hr : r%3=0
    · simp only [if_neg hn,if_pos hr,residues,List.mem_map,List.mem_range]
      constructor
      · rintro ⟨j,hj,e⟩
        exact ⟨j,by omega,e⟩
      · rintro ⟨j,hj,e⟩
        exact ⟨0,by omega,(residue_zero_step a r j hr).symm.trans e⟩
    · simp only [if_neg hn,if_neg hr]
      by_cases h : n≤3
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right (by omega)]
        exact (residue_support a r n (by omega) x).symm

theorem support_cardinality (a r : Int) (n : Nat) :
    (supportRep a r n).Nodup ∧
    (supportRep a r n).length=(if n=0 then 0 else if r%3=0 then 1 else min n 3) ∧
    ∀ x, x ∈ supportRep a r n ↔ x ∈ residues a r n :=
  ⟨support_rep_distinct a r n,support_rep_length a r n,support_rep_exact a r n⟩

#print axioms support_cardinality
end SignalY.Audit.Occurrence