import AuditOccurrenceResidue
import AuditTernaryBundleUnique
namespace SignalY.Audit.Occurrence

def anchors (a r : Int) (n : Nat) : List Int :=
  (List.range n).map (anchor a r)

theorem anchors_length (a r : Int) (n : Nat) :
    (anchors a r n).length=n := by simp [anchors]

theorem anchors_distinct (a r : Int) (n : Nat) (hr : r≠0) :
    (anchors a r n).Nodup := by
  unfold anchors
  exact SignalY.Audit.TernaryRule.map_distinct _ _ List.nodup_range (anchor_injective a r hr)

def residues (a r : Int) (n : Nat) : List Int :=
  (List.range n).map (residue a r)

theorem residues_length (a r : Int) (n : Nat) :
    (residues a r n).length=n := by simp [residues]

theorem residue_reduce (a r : Int) (j : Nat) :
    residue a r j=residue a r (j%3) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j<3
    · rw [Nat.mod_eq_of_lt h]
    · have e : j-3+3=j := by omega
      have lt : j-3<j := by omega
      have p := residue_period a r (j-3)
      rw [e] at p
      rw [p,ih (j-3) lt]
      have hm : (j-3)%3=j%3 := by omega
      rw [hm]

theorem residue_support (a r : Int) (n : Nat) (hn : 3≤n) (x : Int) :
    x ∈ residues a r n ↔ x ∈ residues a r 3 := by
  simp only [residues,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,e⟩
    exact ⟨j%3,by omega,(residue_reduce a r j).symm.trans e⟩
  · rintro ⟨j,hj,e⟩
    exact ⟨j,by omega,e⟩

theorem residue_unit_collision (a r : Int) (i j : Nat) (hr : r%3≠0) :
    residue a r i=residue a r j ↔ i%3=j%3 := by
  have hi := residue_reduce a r i
  have hj := residue_reduce a r j
  rw [hi,hj]
  have bi : i%3<3 := by omega
  have bj : j%3<3 := by omega
  rw [residue_collision]
  have ci : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  have cj : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases ci with ei|ei|ei <;> rcases cj with ej|ej|ej <;> simp [ei,ej] <;> omega

#print axioms anchors_distinct
#print axioms residue_reduce
#print axioms residue_support
#print axioms residue_unit_collision
end SignalY.Audit.Occurrence