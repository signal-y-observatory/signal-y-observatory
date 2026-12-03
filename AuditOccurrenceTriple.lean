import AuditOccurrenceCardinality
namespace SignalY.Audit.Occurrence

def triple (a r s : Int) : Occurrence := [a,a+r,a+r+s]
def tripleMove (a b c d : Int) : Occurrence := [a+d,b+d,c+d]

theorem triple_differences (a r s : Int) :
    differences a [a+r,a+r+s]=[r,s] := by
  simp [differences] <;> omega

theorem triple_recover (a b c : Int) :
    triple a (b-a) (c-b)=[a,b,c] := by
  simp [triple] <;> omega

theorem triple_injective (a r s b u v : Int)
    (h : triple a r s=triple b u v) : a=b ∧ r=u ∧ s=v := by
  simp [triple] at h
  omega

theorem triple_move (a r s d : Int) :
    tripleMove a (a+r) (a+r+s) d=triple (a+d) r s := by
  simp [tripleMove,triple] <;> omega

theorem triple_shape (a b c d : Int) :
    differences (a+d) [b+d,c+d]=differences a [b,c] := by
  simp [differences] <;> omega

theorem aggregate_shape_loss :
    (0:Int)+2=1+1 ∧ triple 0 0 2≠triple 0 1 1 := by decide

theorem triple_replacement_count (h z : Carrier) (a r s d : Int)
    (e : replace h [triple a r s] [triple (a+d) r s]=some z) :
    ∀ k, arityCount k z=arityCount k h := by
  intro k
  have hb := replace_arity_balance h [triple a r s] [triple (a+d) r s] z e k
  simp [arityCount,triple] at hb
  omega

#print axioms triple_differences
#print axioms triple_recover
#print axioms triple_injective
#print axioms triple_move
#print axioms triple_shape
#print axioms aggregate_shape_loss
#print axioms triple_replacement_count
end SignalY.Audit.Occurrence