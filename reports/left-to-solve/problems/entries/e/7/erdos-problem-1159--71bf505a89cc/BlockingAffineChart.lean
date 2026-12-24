import BlockingIncidence

/-! Remove a chosen projective line while retaining its points as
direction witnesses. Rejoining the affine points and these directions
recovers every original line intersection, without assuming a field. -/
namespace Erdos1159AffineChart
open scoped Classical BigOperators
open Finset Erdos1159Blocking
variable {P L : Type*} [Fintype L]

def atInf (I : L → P → Bool) (S : Finset P) (inf : L) : Finset P :=
  S.filter (fun p => I inf p = true)

def offInf (I : L → P → Bool) (S : Finset P) (inf : L) : Finset P :=
  S.filter (fun p => I inf p = false)

noncomputable def parallel (I : L → P → Bool) (inf : L) (d : P) : Finset L :=
  Finset.univ.filter (fun l => l≠inf ∧ I l d = true)

omit [Fintype L] in
/-- The two pieces are disjoint and recover exactly the input points. -/
theorem chart_split (I : L → P → Bool) (S : Finset P) (inf : L) :
    Disjoint (offInf I S inf) (atInf I S inf) ∧
      offInf I S inf ∪ atInf I S inf = S := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    have hi := (Finset.mem_filter.mp hp).2
    have hj := (Finset.mem_filter.mp hq).2
    simp [hi] at hj
  · ext p
    simp only [offInf,atInf,Finset.mem_union,Finset.mem_filter]
    cases h : I inf p <;> simp

omit [Fintype L] in
theorem split_hit (I : L → P → Bool) (S : Finset P) (inf l : L) :
    hit I S l = hit I (offInf I S inf) l + hit I (atInf I S inf) l := by
  simp only [hit,offInf,atInf,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases h : I inf p <;> simp

omit [Fintype L] in
theorem inf_hit (I : L → P → Bool) (S : Finset P) (inf : L) :
    hit I S inf = ((atInf I S inf).card : ℤ) :=
  hit_count I S inf

omit [Fintype L] in
/-- The unique common point of two original lines contributes either
one or zero, according to the actual selected set at infinity. -/
theorem direction_contribution (I : L → P → Bool) (S : Finset P)
    (inf l : L) (d : P)
    (hd : I inf d = true ∧ I l d = true)
    (hu : ∀ p, I inf p = true ∧ I l p = true → p=d) :
    hit I (atInf I S inf) l = if d∈atInf I S inf then 1 else 0 := by
  rw [hit_count]
  by_cases h : d∈atInf I S inf
  · rw [if_pos h]
    have he : ((atInf I S inf).filter fun p => I l p = true) = {d} := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hp,hl⟩
        exact hu p ⟨(Finset.mem_filter.mp hp).2,hl⟩
      · rintro rfl
        exact ⟨h,hd.2⟩
    rw [he]; simp
  · rw [if_neg h]
    have he : ((atInf I S inf).filter fun p => I l p = true) = ∅ := by
      ext p
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      intro hp
      have hh := hu p ⟨(Finset.mem_filter.mp hp.1).2,hp.2⟩
      exact h (hh ▸ hp.1)
    rw [he]; simp

/-- Every line in this parallel class recovers its projective hit
count using the same direction witness. -/
theorem parallel_hit (I : L → P → Bool) (S : Finset P) (inf : L)
    (hmeet : ∀ l, l≠inf → ∃! d, I inf d = true ∧ I l d = true)
    (d : P) (hd : I inf d = true) (l : L) (hl : l∈parallel I inf d) :
    hit I S l = hit I (offInf I S inf) l +
      (if d∈atInf I S inf then 1 else 0) := by
  have hh := (Finset.mem_filter.mp hl).2
  obtain ⟨d0,hd0,hu⟩ := hmeet l hh.1
  have hu' : ∀ p, I inf p = true ∧ I l p = true → p=d := by
    intro p hp
    exact (hu p hp).trans (hu d ⟨hd,hh.2⟩).symm
  rw [split_hit I S inf l,direction_contribution I S inf l d ⟨hd,hh.2⟩ hu']

/-- The local chart conditions are equivalent to the original
projective conditions; no line gets silently dropped. -/
theorem chart_iff (I : L → P → Bool) (S : Finset P) (inf : L)
    (C : ℤ)
    (hmeet : ∀ l, l≠inf → ∃! d, I inf d = true ∧ I l d = true) :
    (∀ l, 1≤hit I S l ∧ hit I S l≤C) ↔
    ((1≤((atInf I S inf).card:ℤ) ∧ ((atInf I S inf).card:ℤ)≤C) ∧
      ∀ d, I inf d = true → ∀ l∈parallel I inf d,
        1≤hit I (offInf I S inf) l+(if d∈atInf I S inf then 1 else 0) ∧
        hit I (offInf I S inf) l+(if d∈atInf I S inf then 1 else 0)≤C) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa only [inf_hit I S inf] using h inf
    · intro d hd l hl
      simpa only [parallel_hit I S inf hmeet d hd l hl] using h l
  · rintro ⟨hi,hp⟩ l
    by_cases hl : l=inf
    · subst l
      simpa only [inf_hit I S inf] using hi
    · obtain ⟨d,hd,_⟩ := hmeet l hl
      have hm : l∈parallel I inf d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hd.2⟩
      rw [parallel_hit I S inf hmeet d hd.1 l hm]
      exact hp d hd.1 l hm

/-- There are precisely q affine lines in a chosen parallel class:
the full pencil through its point at infinity minus the infinity line. -/
theorem parallel_count (I : L → P → Bool) (q : ℕ)
    (hdeg : ∀ p, (Finset.univ.filter fun l => I l p = true).card=q+1)
    (inf : L) (d : P) (hd : I inf d = true) :
    (parallel I inf d).card=q := by
  have hn : inf∉parallel I inf d := by simp [parallel]
  have he : insert inf (parallel I inf d) =
      Finset.univ.filter (fun l => I l d = true) := by
    ext l
    by_cases h : l=inf
    · subst l; simp [hd]
    · simp [parallel,h]
  have hc := Finset.card_insert_of_notMem hn
  rw [he,hdeg] at hc
  omega

/-- Every affine point lies on exactly one line of each parallel
class, witnessed by its unique join with the direction point. -/
theorem one_in_parallel (I : L → P → Bool) (inf : L) (d p : P)
    (hd : I inf d = true) (hp : I inf p = false)
    (huniq : ∀ p r, p≠r → ∃! l, I l p = true ∧ I l r = true) :
    ∑ l∈parallel I inf d, ind I l p = 1 := by
  have hpd : p≠d := by
    intro h; subst p; simp [hd] at hp
  obtain ⟨l,hl,hu⟩ := huniq p d hpd
  have hli : l≠inf := by
    intro h; subst l; simp [hp] at hl
  have he : ((parallel I inf d).filter fun t => I t p = true) = {l} := by
    ext t
    simp only [parallel,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_,htd⟩,htp⟩
      exact hu t ⟨htp,htd⟩
    · rintro rfl
      exact ⟨⟨hli,hl.2⟩,hl.1⟩
  change (∑ l∈parallel I inf d, if I l p then (1:ℤ) else 0)=1
  rw [indicator_count,he]; simp

/-- The same original affine set is counted once in every direction,
not a fresh candidate for each parallel class. -/
theorem parallel_mass (I : L → P → Bool) (S : Finset P) (inf : L) (d : P)
    (hd : I inf d = true)
    (huniq : ∀ p r, p≠r → ∃! l, I l p = true ∧ I l r = true) :
    ∑ l∈parallel I inf d, hit I (offInf I S inf) l =
      ((offInf I S inf).card:ℤ) := by
  unfold hit
  rw [Finset.sum_comm]
  calc
    _ = ∑ _p∈offInf I S inf,(1:ℤ) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact one_in_parallel I inf d p hd (Finset.mem_filter.mp hp).2 huniq
    _ = _ := by simp

/-- The exact common affine mass lies inside each direction's
coverage-and-cap budget. The direction bit consumes one slot for
every line in its class, never merely one line. -/
theorem parallel_mass_budget (I : L → P → Bool) (S : Finset P)
    (inf : L) (q : ℕ) (C : ℤ)
    (hdeg : ∀ p, (Finset.univ.filter fun l => I l p = true).card=q+1)
    (huniq : ∀ p r, p≠r → ∃! l, I l p = true ∧ I l r = true)
    (hmeet : ∀ l, l≠inf → ∃! d, I inf d = true ∧ I l d = true)
    (hvalid : ∀ l, 1≤hit I S l ∧ hit I S l≤C)
    (d : P) (hd : I inf d = true) :
    let δ : ℤ := if d∈atInf I S inf then 1 else 0
    (q:ℤ)*(1-δ)≤((offInf I S inf).card:ℤ) ∧
      ((offInf I S inf).card:ℤ)≤(q:ℤ)*(C-δ) := by
  let δ : ℤ := if d∈atInf I S inf then 1 else 0
  have hrow (l : L) (hl : l∈parallel I inf d) :
      1-δ≤hit I (offInf I S inf) l ∧ hit I (offInf I S inf) l≤C-δ := by
    have h := (hvalid l)
    rw [parallel_hit I S inf hmeet d hd l hl] at h
    change 1≤hit I (offInf I S inf) l+δ ∧
      hit I (offInf I S inf) l+δ≤C at h
    constructor <;> omega
  have hl := Finset.sum_le_sum (s:=parallel I inf d) (fun l hl => (hrow l hl).1)
  have hu := Finset.sum_le_sum (s:=parallel I inf d) (fun l hl => (hrow l hl).2)
  rw [parallel_mass I S inf d hd huniq,Finset.sum_const,parallel_count I q hdeg inf d hd] at hl hu
  exact ⟨by simpa using hl,by simpa using hu⟩

#print axioms chart_split
#print axioms split_hit
#print axioms inf_hit
#print axioms direction_contribution
#print axioms parallel_hit
#print axioms chart_iff
#print axioms parallel_count
#print axioms one_in_parallel
#print axioms parallel_mass
#print axioms parallel_mass_budget
end Erdos1159AffineChart
