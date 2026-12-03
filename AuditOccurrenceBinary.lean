import AuditOccurrenceReplay
namespace SignalY.Audit.Occurrence

def edge (a r : Int) : Occurrence := [a,a+r]
def chain (a r : Int) : Nat → Carrier
  | 0 => [edge a r]
  | k+1 => edge a r :: chain (a+r) r k

def locked (r : Int) (o : Occurrence) : Prop :=
  ∃ a, o=edge a r

theorem successor_difference (a b : Int) :
    (2*b-a)-b=b-a := by omega

theorem edge_difference (a r : Int) :
    differences a [a+r]=[r] := by
  simp [differences] <;> omega

theorem chain_locked (a r : Int) (k : Nat) :
    ∀ o ∈ chain a r k, locked r o := by
  induction k generalizing a with
  | zero =>
    intro o h
    have e : o=edge a r := by simpa [chain] using h
    exact ⟨a,e⟩
  | succ k ih =>
    intro o h
    change o ∈ edge a r :: chain (a+r) r k at h
    rcases List.mem_cons.mp h with e|e
    · exact ⟨a,e⟩
    · exact ih (a+r) o e

theorem chain_count (a r : Int) (k : Nat) :
    arityCount 2 (chain a r k)=k+1 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change 1+arityCount 2 (chain (a+r) r k)=k+1+1
    rw [ih]
    omega

theorem chain_length (a r : Int) (k : Nat) :
    (chain a r k).length=k+1 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [chain,List.length_cons,ih]

theorem extension_admitted (h : Carrier) (a r : Int)
    (hm : edge a r ∈ h) :
    ∃ z, replace h [edge a r] [edge a r,edge (a+r) r]=some z := by
  obtain ⟨z,hz⟩ := consume_one_exists (edge a r) h hm
  exact ⟨z++[edge a r,edge (a+r) r],by simp [replace,consume,hz]⟩

theorem extension_count (h z : Carrier) (a r : Int)
    (e : replace h [edge a r] [edge a r,edge (a+r) r]=some z) :
    arityCount 2 z=arityCount 2 h+1 := by
  have hb := replace_arity_balance h [edge a r] [edge a r,edge (a+r) r] z e 2
  change arityCount 2 z+1=arityCount 2 h+2 at hb
  omega

#print axioms successor_difference
#print axioms chain_locked
#print axioms chain_count
#print axioms extension_admitted
#print axioms extension_count
end SignalY.Audit.Occurrence