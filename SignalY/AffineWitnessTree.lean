import SignalY.AffineStageGrowth
namespace SignalY.AffineWitnessTree
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth Tracework.RecursiveGrowth

inductive Tree (n : Nat) where
  | leaf : Word n → Tree n
  | fork : Tree n → Tree n → Tree n

def eval : Tree n → Word n
  | .leaf w => w
  | .fork a b => wordThird (eval a) (eval b)

def depth : Tree n → Nat
  | .leaf _ => 0
  | .fork a b => max (depth a) (depth b) + 1

def leaves : Tree n → Nat
  | .leaf _ => 1
  | .fork a b => leaves a + leaves b

def admitted (s : Word n → Prop) : Tree n → Prop
  | .leaf w => s w
  | .fork a b => admitted s a ∧ admitted s b

theorem leaf_bound (v : Tree n) : leaves v ≤ 2^depth v := by
  induction v with
  | leaf w => simp [leaves,depth]
  | fork a b ha hb =>
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left (depth a) (depth b))
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right (depth a) (depth b))
    simp only [leaves,depth,Nat.pow_succ]
    omega

theorem tree_sound (s : Word n → Prop) (v : Tree n) (h : admitted s v) :
    Iterate s (depth v) (eval v) := by
  induction v with
  | leaf w => exact h
  | fork a b ha hb =>
    change Saturate (Iterate s (max (depth a) (depth b))) (wordThird (eval a) (eval b))
    exact Or.inr ⟨eval a,eval b,
      iterate_mono_time s _ _ (Nat.le_max_left _ _) _ (ha h.1),
      iterate_mono_time s _ _ (Nat.le_max_right _ _) _ (hb h.2),rfl⟩

theorem tree_complete (s : Word n → Prop) (t : Nat) (w : Word n)
    (h : Iterate s t w) :
    ∃ v : Tree n, admitted s v ∧ depth v ≤ t ∧ eval v = w := by
  induction t generalizing w with
  | zero => exact ⟨.leaf w,h,Nat.le_refl _,rfl⟩
  | succ t ih =>
    rcases h with h | ⟨a,b,ha,hb,e⟩
    · obtain ⟨v,hv,hd,he⟩ := ih w h
      exact ⟨v,hv,by omega,he⟩
    · obtain ⟨u,hu,du,eu⟩ := ih a ha
      obtain ⟨v,hv,dv,ev⟩ := ih b hb
      refine ⟨.fork u v,⟨hu,hv⟩,?_,?_⟩
      · change max (depth u) (depth v)+1 ≤ t+1
        omega
      · change wordThird (eval u) (eval v) = w
        rw [eu,ev,e]

theorem stage_tree_iff (s : Word n → Prop) (t : Nat) (w : Word n) :
    Iterate s t w ↔ ∃ v : Tree n, admitted s v ∧ depth v ≤ t ∧ eval v = w := by
  constructor
  · exact tree_complete s t w
  · rintro ⟨v,hv,hd,rfl⟩
    exact iterate_mono_time s _ _ hd _ (tree_sound s v hv)

#print axioms leaf_bound
#print axioms tree_sound
#print axioms tree_complete
#print axioms stage_tree_iff
end SignalY.AffineWitnessTree

namespace SignalY.AffineWitnessTree
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice Tracework.RecursiveGrowth

def coefficientSum : Tree n → Fin 3
  | .leaf _ => 1
  | .fork a b => 0 - (coefficientSum a + coefficientSum b)

def weightedEval : Tree n → Space n
  | .leaf w => coords n w
  | .fork a b => fun i => 0 - (weightedEval a i + weightedEval b i)

theorem coefficient_conservation (v : Tree n) : coefficientSum v = 1 := by
  induction v with
  | leaf w => rfl
  | fork a b ha hb =>
    simp only [coefficientSum,ha,hb]
    decide

theorem weighted_eval_exact (v : Tree n) : weightedEval v = coords n (eval v) := by
  induction v with
  | leaf w => rfl
  | fork a b ha hb =>
    funext i
    change 0 - (weightedEval a i + weightedEval b i) =
      coords n (wordThird (eval a) (eval b)) i
    rw [ha,hb]
    unfold wordThird
    rw [coords_word]
    exact (by decide : ∀ x y : Fin 3, 0-(x+y)=x+x-y) _ _

#print axioms coefficient_conservation
#print axioms weighted_eval_exact
end SignalY.AffineWitnessTree

namespace SignalY.AffineWitnessTree
open SignalY.Recovery Tracework.RecursiveGrowth

def signedLeaves : Tree n → List (Fin 3 × Word n)
  | .leaf w => [(1,w)]
  | .fork a b =>
    (signedLeaves a ++ signedLeaves b).map (fun p => (0-p.1,p.2))

def bundleSum : List (Fin 3 × Word n) → Fin 3
  | [] => 0
  | p::ps => p.1 + bundleSum ps

def bundleEval (i : Fin n) : List (Fin 3 × Word n) → Fin 3
  | [] => 0
  | p::ps => p.1 * coords n p.2 i + bundleEval i ps

theorem signed_length (v : Tree n) : (signedLeaves v).length = leaves v := by
  induction v with
  | leaf w => rfl
  | fork a b ha hb => simp [signedLeaves,leaves,ha,hb]

private theorem bundleSum_append (a b : List (Fin 3 × Word n)) :
    bundleSum (a++b) = bundleSum a + bundleSum b := by
  induction a with
  | nil =>
    exact (by decide : ∀ x : Fin 3, x=0+x) _
  | cons p ps ih =>
    simp only [List.cons_append,bundleSum,ih]
    exact (by decide : ∀ x y z : Fin 3, x+(y+z)=(x+y)+z) _ _ _

private theorem bundleSum_neg (a : List (Fin 3 × Word n)) :
    bundleSum (a.map (fun p => (0-p.1,p.2))) = 0-bundleSum a := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,bundleSum,ih]
    exact (by decide : ∀ x y : Fin 3, (0-x)+(0-y)=0-(x+y)) _ _

theorem signed_conservation (v : Tree n) : bundleSum (signedLeaves v) = coefficientSum v := by
  induction v with
  | leaf w => rfl
  | fork a b ha hb =>
    simp only [signedLeaves,bundleSum_neg,bundleSum_append,ha,hb,coefficientSum]

private theorem bundleEval_append (i : Fin n) (a b : List (Fin 3 × Word n)) :
    bundleEval i (a++b) = bundleEval i a + bundleEval i b := by
  induction a with
  | nil => exact (by decide : ∀ x : Fin 3, x=0+x) _
  | cons p ps ih =>
    simp only [List.cons_append,bundleEval,ih]
    exact (by decide : ∀ x y z : Fin 3, x+(y+z)=(x+y)+z) _ _ _

private theorem bundleEval_neg (i : Fin n) (a : List (Fin 3 × Word n)) :
    bundleEval i (a.map (fun p => (0-p.1,p.2))) = 0-bundleEval i a := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,bundleEval,ih]
    exact (by decide : ∀ x y z : Fin 3, (0-x)*y+(0-z)=0-(x*y+z)) _ _ _

theorem signed_eval (v : Tree n) (i : Fin n) :
    bundleEval i (signedLeaves v) = weightedEval v i := by
  induction v with
  | leaf w =>
    exact (by decide : ∀ x : Fin 3, 1*x+0=x) _
  | fork a b ha hb =>
    simp only [signedLeaves,bundleEval_neg,bundleEval_append,ha,hb,weightedEval]

#print axioms signed_length
#print axioms signed_conservation
#print axioms signed_eval
end SignalY.AffineWitnessTree

namespace SignalY.AffineWitnessTree
open SignalY.Recovery Tracework.RecursiveGrowth

def bundleDisplacement (o : Word n) (i : Fin n) : List (Fin 3 × Word n) → Fin 3
  | [] => 0
  | p::ps => p.1 * (coords n p.2 i - coords n o i) + bundleDisplacement o i ps

theorem bundle_displacement_exact (o : Word n) (i : Fin n) (l : List (Fin 3 × Word n)) :
    bundleDisplacement o i l = bundleEval i l - bundleSum l * coords n o i := by
  induction l with
  | nil =>
    exact (by decide : ∀ x : Fin 3, 0=0-0*x) _
  | cons p ps ih =>
    simp only [bundleDisplacement,bundleEval,bundleSum,ih]
    exact (by decide : ∀ c x a y z : Fin 3,
      c*(x-a)+(y-z*a)=(c*x+y)-(c+z)*a) _ _ _ _ _

theorem anchored_signed_displacement (o : Word n) (v : Tree n) (i : Fin n) :
    bundleDisplacement o i (signedLeaves v) = coords n (eval v) i - coords n o i := by
  rw [bundle_displacement_exact,signed_eval,weighted_eval_exact,signed_conservation,coefficient_conservation]
  exact (by decide : ∀ x a : Fin 3, x-1*a=x-a) _ _

#print axioms bundle_displacement_exact
#print axioms anchored_signed_displacement
end SignalY.AffineWitnessTree

namespace SignalY.AffineWitnessTree
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineProjection

def projectTree (n k : Nat) : Tree (k+n) → Tree n
  | .leaf w => .leaf (truncate n k w)
  | .fork a b => .fork (projectTree n k a) (projectTree n k b)

theorem project_eval (n k : Nat) (v : Tree (k+n)) :
    eval (projectTree n k v) = truncate n k (eval v) := by
  induction v with
  | leaf w => rfl
  | fork a b ha hb =>
    change wordThird (eval (projectTree n k a)) (eval (projectTree n k b)) =
      truncate n k (wordThird (eval a) (eval b))
    rw [ha,hb,affine_parent]

theorem project_depth (n k : Nat) (v : Tree (k+n)) :
    depth (projectTree n k v) = depth v := by
  induction v with
  | leaf w => rfl
  | fork a b ha hb => simp [projectTree,depth,ha,hb]

theorem project_leaves (n k : Nat) (v : Tree (k+n)) :
    leaves (projectTree n k v) = leaves v := by
  induction v with
  | leaf w => rfl
  | fork a b ha hb => simp [projectTree,leaves,ha,hb]

theorem project_signed (n k : Nat) (v : Tree (k+n)) :
    signedLeaves (projectTree n k v) =
      (signedLeaves v).map (fun p => (p.1,truncate n k p.2)) := by
  induction v with
  | leaf w => rfl
  | fork a b ha hb =>
    simp only [projectTree,signedLeaves,ha,hb,List.map_append,List.map_map]
    rfl

theorem project_admitted (n k : Nat) (s : Word (k+n) → Prop)
    (v : Tree (k+n)) (h : admitted s v) :
    admitted (Image n k s) (projectTree n k v) := by
  induction v with
  | leaf w => exact ⟨w,h,rfl⟩
  | fork a b ha hb => exact ⟨ha h.1,hb h.2⟩

theorem project_anchored_bundle (n k : Nat) (o : Word (k+n))
    (v : Tree (k+n)) (i : Fin n) :
    bundleDisplacement (truncate n k o) i
      ((signedLeaves v).map (fun p => (p.1,truncate n k p.2))) =
      coords n (truncate n k (eval v)) i - coords n (truncate n k o) i := by
  rw [← project_signed,anchored_signed_displacement,project_eval]

#print axioms project_eval
#print axioms project_depth
#print axioms project_leaves
#print axioms project_signed
#print axioms project_admitted
#print axioms project_anchored_bundle
end SignalY.AffineWitnessTree

namespace SignalY.AffineWitnessTree
open SignalY.Recovery SignalY.AffineLattice SignalY.CylinderConnection SignalY.AffineStageGrowth SignalY.AffineProjection

theorem project_eval_residue (n k : Nat) (v : Tree (k+n)) :
    encode n (eval (projectTree n k v)) = encode (k+n) (eval v) % 3^n := by
  rw [project_eval]
  exact connected_parent n k (eval v)

theorem residue_tree_iff (n k : Nat) (s : Word (k+n) → Prop) (t : Nat) (p : Word n) :
    ResidueImage n k (Iterate s t) (encode n p) ↔
      ∃ v : Tree (k+n), admitted s v ∧ depth v ≤ t ∧
        eval (projectTree n k v) = p := by
  constructor
  · rintro ⟨w,hw,hr⟩
    obtain ⟨v,hv,hd,he⟩ := tree_complete s t w hw
    refine ⟨v,hv,hd,?_⟩
    apply carrier_index_injective
    apply Fin.ext
    change encode n (eval (projectTree n k v)) = encode n p
    rw [project_eval_residue,he]
    exact hr
  · rintro ⟨v,hv,hd,he⟩
    refine ⟨eval v,iterate_mono_time s _ _ hd _ (tree_sound s v hv),?_⟩
    rw [← project_eval_residue,he]

#print axioms project_eval_residue
#print axioms residue_tree_iff
end SignalY.AffineWitnessTree
