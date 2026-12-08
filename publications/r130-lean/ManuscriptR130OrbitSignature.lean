import AuditTernaryFiniteAdmission

/-! R130 §3.5.3, Derivation III, over the native ternary coordinate evaluator. -/
namespace SignalY.ManuscriptR130OrbitSignature

open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem signature_exists_bounded {n : Nat} (p : Rule n) (a : Space n) :
    ∃ m l, canonicalSignature p a m l ∧ m ≤ n ∧ 0 < l ∧ m+l ≤ 3^n := by
  obtain ⟨m,l,h,hm⟩ := canonical_exists p a
  exact ⟨m,l,h,hm,h.1.1,(history_count p a m l h).2.2⟩

theorem unique_signature {n : Nat} (p : Rule n) (a : Space n) (m l m' l' : Nat)
    (h : canonicalSignature p a m l) (h' : canonicalSignature p a m' l') :
    (m,l) = (m',l') := Prod.ext
      (canonical_unique p a m l m' l' h h').1 (canonical_unique p a m l m' l' h h').2

theorem signature_repeats {n : Nat} (w : OrbitWitness n) (s : Nat) :
    iterateEval w.rule (w.transient+s+w.period) w.origin =
      iterateEval w.rule (w.transient+s) w.origin :=
  canonical_continuation _ _ _ _ w.canonical s

theorem exact_history_size {n : Nat} (w : OrbitWitness n) :
    (retainedHistory w).Nodup ∧ (retainedHistory w).length = w.transient+w.period ∧
      (retainedHistory w).length ≤ 3^n := by
  obtain ⟨hd,hl,hb⟩ := history_count _ _ _ _ w.canonical
  exact ⟨hd,hl,hl.symm ▸ hb⟩

/-- The time-index residue lives in the exact retained history, not in a coordinate quotient. -/
def historyIndex {n : Nat} (w : OrbitWitness n) (k : Nat) : Fin (retainedHistory w).length :=
  ⟨orbitIndex w.transient w.period k, by
    rw [(exact_history_size w).2.1]
    exact orbitIndex_bound _ _ _ w.canonical.1.1⟩

theorem history_lookup {n : Nat} (w : OrbitWitness n) (k : Nat) :
    (retainedHistory w)[(historyIndex w k).val]'(historyIndex w k).isLt =
      iterateEval w.rule k w.origin := by
  unfold retainedHistory orbitHistory
  rw [List.getElem_ofFn]
  exact (orbit_recover _ _ _ _ w.canonical k).symm

theorem same_observation_iff_same_index {n : Nat} (w : OrbitWitness n) (i j : Nat) :
    iterateEval w.rule i w.origin = iterateEval w.rule j w.origin ↔
      orbitIndex w.transient w.period i = orbitIndex w.transient w.period j := by
  constructor
  · intro h
    let u : Fin (w.transient+w.period) :=
      ⟨orbitIndex w.transient w.period i, orbitIndex_bound _ _ _ w.canonical.1.1⟩
    let v : Fin (w.transient+w.period) :=
      ⟨orbitIndex w.transient w.period j, orbitIndex_bound _ _ _ w.canonical.1.1⟩
    have he : iterateEval w.rule u.val w.origin = iterateEval w.rule v.val w.origin :=
      (orbit_recover _ _ _ _ w.canonical i).symm.trans
        (h.trans (orbit_recover _ _ _ _ w.canonical j))
    exact congrArg Fin.val (orbit_history_distinct _ _ _ _ w.canonical he)
  · intro he
    calc
      iterateEval w.rule i w.origin =
        iterateEval w.rule (orbitIndex w.transient w.period i) w.origin :=
        orbit_recover _ _ _ _ w.canonical i
      _ = iterateEval w.rule (orbitIndex w.transient w.period j) w.origin :=
        congrArg (fun k => iterateEval w.rule k w.origin) he
      _ = iterateEval w.rule j w.origin := (orbit_recover _ _ _ _ w.canonical j).symm

theorem finite_history_admission {n : Nat} (p : Rule n) (a : Space n) (m l : Nat) :
    (0 < l ∧ iterateEval p (m+l) a = iterateEval p m a ∧
      Function.Injective (fun i : Fin (m+l) => iterateEval p i.val a)) ↔
      canonicalSignature p a m l := by
  rw [← finite_admission_exact]
  constructor
  · rintro ⟨hp,he,hi⟩
    exact ⟨⟨hp,he⟩,hi⟩
  · rintro ⟨⟨hp,he⟩,hi⟩
    exact ⟨hp,he,hi⟩

theorem origin_and_rule_determine_witness {n : Nat} (w z : OrbitWitness n) :
    (w.rule = z.rule ∧ w.origin = z.origin) ↔ w = z := by
  constructor
  · rintro ⟨hr,ha⟩
    exact witness_identity w z hr ha
  · rintro rfl
    exact ⟨rfl,rfl⟩

def plusOne : Rule 1 := ⟨fun _ _ => 1, fun _ => 1⟩

theorem plusOne_eval (a : Space 1) (i : Fin 1) : eval plusOne a i = a i + 1 := by
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  subst i
  change (((1 : Fin 3) * a 0) + 0) + 1 = a 0 + 1
  exact (by decide : ∀ x : Fin 3, ((1*x)+0)+1=x+1) (a 0)

private theorem plusOne2 (a : Space 1) (i : Fin 1) :
    iterateEval plusOne 2 a i = (a i+1)+1 := by
  change eval plusOne (eval plusOne a) i = _
  rw [plusOne_eval,plusOne_eval]

private theorem plusOne3 (a : Space 1) : iterateEval plusOne 3 a = a := by
  funext i
  change eval plusOne (iterateEval plusOne 2 a) i = a i
  rw [plusOne_eval, plusOne2]
  exact (by decide : ∀ v : Fin 3, ((v+1)+1)+1=v) (a i)

theorem plusOne_signature_all_origins (a : Space 1) : canonicalSignature plusOne a 0 3 := by
  apply (finite_history_admission plusOne a 0 3).mp
  refine ⟨by decide,plusOne3 a,?_⟩
  intro i j h
  have hv := congrFun h (0 : Fin 1)
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have H1 : ∀ v : Fin 3, v+1 ≠ v := by decide
  have H2 : ∀ v : Fin 3, (v+1)+1 ≠ v := by decide
  have H3 : ∀ v : Fin 3, (v+1)+1 ≠ v+1 := by decide
  have sep : ∀ u v : Nat, u < 3 → v < 3 → u < v →
      iterateEval plusOne u a 0 ≠ iterateEval plusOne v a 0 := by
    intro u v hu hv huv he
    have cases : (u=0 ∧ v=1) ∨ (u=0 ∧ v=2) ∨ (u=1 ∧ v=2) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change a 0 = eval plusOne a 0 at he
      exact H1 _ ((plusOne_eval a 0).symm.trans he.symm)
    · change a 0 = iterateEval plusOne 2 a 0 at he
      exact H2 _ ((plusOne2 a 0).symm.trans he.symm)
    · change eval plusOne a 0 = iterateEval plusOne 2 a 0 at he
      rw [plusOne_eval,plusOne2] at he
      exact H3 _ he.symm
  by_cases hlt : i.val < j.val
  · exact False.elim (sep _ _ hi hj hlt hv)
  · by_cases hgt : j.val < i.val
    · exact False.elim (sep _ _ hj hi hgt hv.symm)
    · omega

theorem signature_does_not_recover_origin :
    ¬ ∃ recover : Nat × Nat → Space 1,
      ∀ a : Space 1, ∀ m l, canonicalSignature plusOne a m l → recover (m,l) = a := by
  rintro ⟨f,h⟩
  have h0 := h (fun _ => (0 : Fin 3)) 0 3 (plusOne_signature_all_origins _)
  have h1 := h (fun _ => (1 : Fin 3)) 0 3 (plusOne_signature_all_origins _)
  exact (by decide : (0 : Fin 3) ≠ 1) (congrFun (h0.symm.trans h1) 0)

#print axioms signature_exists_bounded
#print axioms unique_signature
#print axioms signature_repeats
#print axioms exact_history_size
#print axioms history_lookup
#print axioms same_observation_iff_same_index
#print axioms finite_history_admission
#print axioms origin_and_rule_determine_witness
#print axioms plusOne_eval
#print axioms plusOne_signature_all_origins
#print axioms signature_does_not_recover_origin

end SignalY.ManuscriptR130OrbitSignature
