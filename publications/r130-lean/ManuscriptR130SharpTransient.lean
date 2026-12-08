import AuditTernaryTransient

/-! R130 §3.5.2 Derivation II, using the repository's native ternary evaluator. -/
namespace SignalY.ManuscriptR130SharpTransient

open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem kernel_preimage_and_stability {n : Nat} (p : Rule n) (k s : Nat) (r : Space n) :
    (collisionKernel p (k+1) r ↔ collisionKernel p k (linear p r)) ∧
      (collisionKernel p n r ↔ collisionKernel p (n+s) r) :=
  ⟨kernel_preimage p k r, kernel_dimension_stable p s r⟩

theorem independent_before_decay {n k : Nat} (p : Rule n) (r : Space n)
    (h : collisionKernel p k r) (hn : ¬ collisionKernel p (k-1) r) : k ≤ n :=
  independent_dimension _ (movement_independent p k r h hn)

theorem affine_collision_stabilizes {n : Nat} (p : Rule n) (s : Nat) (a b : Space n) :
    iterateEval p n a = iterateEval p n b ↔
      iterateEval p (n+s) a = iterateEval p (n+s) b :=
  collision_dimension_stable p s a b

def stableStep {n : Nat} (p : Rule n) :
    {y // stableImage p y} → {y // stableImage p y} :=
  fun y => ⟨eval p y.val, stable_forward p y.val y.property⟩

theorem affine_stable_image_bijective {n : Nat} (p : Rule n) :
    (∀ a b, stableStep p a = stableStep p b → a = b) ∧
      (∀ y, ∃ x, stableStep p x = y) := by
  constructor
  · intro a b h
    exact Subtype.ext (stable_injective p _ _ a.property b.property (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx,he⟩ := (stable_image_exact p y.val).2 y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem affine_images_stabilize {n : Nat} (p : Rule n) (s : Nat) (y : Space n) :
    (∃ a, iterateEval p (n+s) a = y) ↔ stableImage p y := by
  induction s generalizing y with
  | zero => rfl
  | succ s ih =>
    constructor
    · rintro ⟨a,he⟩
      change eval p (iterateEval p (n+s) a) = y at he
      exact he ▸ stable_forward p _ ((ih _).mp ⟨a,rfl⟩)
    · intro hy
      obtain ⟨z,hz,he⟩ := (stable_image_exact p y).mpr hy
      obtain ⟨a,ha⟩ := (ih z).mpr hz
      exact ⟨a,by
        change eval p (iterateEval p (n+s) a) = y
        rw [ha,he]⟩

theorem affine_period_from_dimension {n : Nat} (p : Rule n) (a : Space n) :
    ∃ lam, 0 < lam ∧ lam ≤ 3^n ∧
      ∀ s, iterateEval p (n+s+lam) a = iterateEval p (n+s) a :=
  dimension_period p a

theorem affine_transient_bound {n : Nat} (p : Rule n) (a : Space n) :
    ∃ mu lam, mu ≤ n ∧ 0 < lam ∧ lam ≤ 3^n ∧
      ∀ s, iterateEval p (mu+s+lam) a = iterateEval p (mu+s) a :=
  dimension_transient p a

/-- Zero translation; each row reads exactly the next input coordinate. -/
def nilpotentShift (n : Nat) : Rule n :=
  ⟨fun i j => if j.val = i.val+1 then 1 else 0, zero n⟩

theorem shift_eval {n : Nat} (a : Space n) (i : Fin n) :
    eval (nilpotentShift n) a i =
      if h : i.val+1 < n then a ⟨i.val+1,h⟩ else 0 := by
  have add0 : ∀ x : Fin 3, x+0=x := by decide
  have mul0 : ∀ x : Fin 3, 0*x=0 := by decide
  have mul1 : ∀ x : Fin 3, 1*x=x := by decide
  unfold eval
  change sum3 n (fun j => (if j.val = i.val+1 then 1 else 0) * a j) + 0 = _
  rw [add0]
  split
  · rename_i h
    let j₀ : Fin n := ⟨i.val+1,h⟩
    have he : (fun j : Fin n => (if j.val = i.val+1 then 1 else 0) * a j) =
        fun j => if j = j₀ then a j₀ else 0 := by
      funext j
      by_cases hj : j = j₀
      · subst j
        simp [j₀, mul1]
      · have hv : j.val ≠ i.val+1 := fun hh => hj (Fin.ext hh)
        simp [hj,hv,mul0]
    rw [he,sum_single]
  · rename_i h
    have he : (fun j : Fin n => (if j.val = i.val+1 then 1 else 0) * a j) = fun _ => 0 := by
      funext j
      have hv : j.val ≠ i.val+1 := fun hj => h (hj ▸ j.isLt)
      simp [hv,mul0]
    rw [he,sum_zero]

def lastBasis (n : Nat) : Space n := fun i => if i.val+1=n then 1 else 0

theorem last_basis_exact {n : Nat} (hn : 0<n) :
    lastBasis n = basis (⟨n-1,by omega⟩ : Fin n) := by
  funext i
  unfold lastBasis basis
  have h : i.val+1=n ↔ i = (⟨n-1,by omega⟩ : Fin n) := by
    rw [Fin.ext_iff]
    change i.val+1=n ↔ i.val=n-1
    omega
  simp only [h]

theorem shift_from_last {n : Nat} (k : Nat) (i : Fin n) :
    iterateEval (nilpotentShift n) k (lastBasis n) i =
      if i.val+k+1=n then 1 else 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change eval (nilpotentShift n) (iterateEval (nilpotentShift n) k (lastBasis n)) i = _
    rw [shift_eval]
    split
    · rename_i h
      rw [ih ⟨i.val+1,h⟩]
      have he : (i.val+1+k+1=n) ↔ (i.val+(k+1)+1=n) := by omega
      change (if i.val+1+k+1=n then (1 : Fin 3) else 0) = _
      simp only [he]
    · rename_i h
      have he : i.val+(k+1)+1 ≠ n := by omega
      simp [he]

theorem shift_zero_after {n k : Nat} (h : n ≤ k) :
    iterateEval (nilpotentShift n) k (lastBasis n) = zero n := by
  funext i
  have hi : i.val+k+1 ≠ n := by omega
  simp only [shift_from_last, ite_eq_right hi, zero]

theorem shift_no_early_return {n k q : Nat} (hk : k < n) (hq : 0 < q) :
    iterateEval (nilpotentShift n) (k+q) (lastBasis n) ≠
      iterateEval (nilpotentShift n) k (lastBasis n) := by
  intro h
  let i : Fin n := ⟨n-1-k,by omega⟩
  have e := congrFun h i
  have h0 : i.val+k+1=n := by dsimp [i]; omega
  have h1 : i.val+(k+q)+1≠n := by omega
  rw [shift_from_last, shift_from_last, ite_eq_left h0, ite_eq_right h1] at e
  exact (by decide : (0 : Fin 3) ≠ 1) e

theorem shift_attains_bound {n : Nat} (hn : 0<n) :
    (∀ k < n, ∀ q, 0<q →
      iterateEval (nilpotentShift n) (k+q) (basis (⟨n-1,by omega⟩ : Fin n)) ≠
      iterateEval (nilpotentShift n) k (basis (⟨n-1,by omega⟩ : Fin n))) ∧
    (∀ s, iterateEval (nilpotentShift n) (n+s+1) (basis (⟨n-1,by omega⟩ : Fin n)) =
      iterateEval (nilpotentShift n) (n+s) (basis (⟨n-1,by omega⟩ : Fin n))) := by
  rw [← last_basis_exact hn]
  constructor
  · intro k hk q hq
    exact shift_no_early_return hk hq
  · intro s
    rw [shift_zero_after (by omega : n ≤ n+s+1), shift_zero_after (by omega : n ≤ n+s)]

#print axioms kernel_preimage_and_stability
#print axioms independent_before_decay
#print axioms affine_collision_stabilizes
#print axioms affine_stable_image_bijective
#print axioms affine_images_stabilize
#print axioms affine_period_from_dimension
#print axioms affine_transient_bound
#print axioms shift_eval
#print axioms last_basis_exact
#print axioms shift_from_last
#print axioms shift_zero_after
#print axioms shift_no_early_return
#print axioms shift_attains_bound

end SignalY.ManuscriptR130SharpTransient
