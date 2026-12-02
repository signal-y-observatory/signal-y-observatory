import SignalY.AffineEuclideanRecovery
namespace SignalY.GlueAB
-- A: original pivot coefficients. B: glue coordinates.
def forward (a b : Int) : Int × Int := (3*a,3*b)
def backward (a b : Int) : Int × Int := (a/3,b/3)
theorem recovery (a b : Int) : backward (forward a b).1 (forward a b).2 = (a,b) := by simp [forward,backward]
theorem residue_recovery (a : Int) : 3*(a/3)+a%3=a := by omega
theorem residue_unique (a b : Int) (h : a/3=b/3) (r : a%3=b%3) : a=b := by omega
theorem index_classes : ((List.range 3).flatMap (fun a => (List.range 3).map (fun b => (a,b)))).length = 9 := by decide
theorem determinant_recovery (d : Int) (h : 81=9^2*d) : d=1 := by omega
end SignalY.GlueAB
namespace SignalY.GlueAB
-- Each coordinate has a block and a local E6 basis index.
def q (j : Nat) : Int := [1,5,6,3,4,2][j]?.getD 0
def glue (a b : Int) (i j : Nat) : Int := (if i=0 then a else if i=1 then b else if i=2 then a+b else a+2*b)*q j
theorem pivot_a (a b : Int) : glue a b 0 0 = a := by simp [glue,q]
theorem pivot_b (a b : Int) : glue a b 1 0 = b := by simp [glue,q]
theorem glue_linear (a b c d : Int) (i j : Nat) : glue (a+c) (b+d) i j = glue a b i j + glue c d i j := by
 unfold glue
 by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> simp [h0,h1,h2,Int.add_mul,Int.mul_add] <;> omega
 theorem coordinate_recovery (x g : Int) (h : x % 3 = g % 3) : 3*((x-g)/3)+g=x := by omega
 theorem pivot_span (a b : Int) : glue a b 0 0 = a /\ glue a b 1 0 = b := And.intro (pivot_a a b) (pivot_b a b)
end SignalY.GlueAB
namespace SignalY.GlueAB
open SignalY.ThreeLatticeSequence SignalY.AffineEuclideanRecovery
 theorem affine_glue {n k : Nat} (cs : List Int) (s : LockedState Nat Int (coefficientRoot cs) (k+n)) (a b : Int) (ha : (advance s).relation 0 a) (hb : (advance s).relation 6 b) : cs[0]? = some a /\ cs[6]? = some b /\ glue a b 0 0 = a /\ glue a b 1 0 = b := by
  rw [advance_locked] at ha hb
  exact And.intro ha (And.intro hb (pivot_span a b))
end SignalY.GlueAB
namespace SignalY.GlueAB
open SignalY.ThreeLatticeSequence SignalY.AffineEuclideanRecovery
 theorem affine_coordinate_span {n k : Nat} (cs : List Int) (s : LockedState Nat Int (coefficientRoot cs) (k+n)) (a b : Int) (x : Nat -> Nat -> Int) (ha : (advance s).relation 0 a) (hb : (advance s).relation 6 b) (h : forall i j, x i j % 3 = glue a b i j % 3) : cs[0]? = some a /\ cs[6]? = some b /\ (forall i j, 3*((x i j-glue a b i j)/3)+glue a b i j=x i j) := by
  rw [advance_locked] at ha hb
  exact And.intro ha (And.intro hb (fun i j => coordinate_recovery (x i j) (glue a b i j) (h i j)))
end SignalY.GlueAB
namespace SignalY.GlueAB
 def member (x : Nat -> Nat -> Int) : Prop := Exists fun a : Int => Exists fun b : Int => forall i j, x i j % 3 = glue a b i j % 3
 theorem pivot_member (x : Nat -> Nat -> Int) (h : member x) : forall i j, x i j % 3 = glue (x 0 0) (x 1 0) i j % 3 := by
  obtain ⟨a,b,h⟩ := h
  have ha := h 0 0
  have hb := h 1 0
  rw [pivot_a] at ha
  rw [pivot_b] at hb
  intro i j
  rw [h i j]
  unfold glue
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> simp [h0,h1,h2,Int.mul_emod,Int.add_emod,ha,hb]
 theorem full_span (x : Nat -> Nat -> Int) (h : member x) : forall i j, 3*((x i j-glue (x 0 0) (x 1 0) i j)/3)+glue (x 0 0) (x 1 0) i j=x i j := fun i j => coordinate_recovery _ _ (pivot_member x h i j)
end SignalY.GlueAB
namespace SignalY.GlueAB
 def synth (a b : Int) (r : Fin 4 -> Fin 6 -> Int) (i : Fin 4) (j : Fin 6) : Int := glue a b i.val j.val + 3*r i j
 theorem independent (a b c d : Int) (r t : Fin 4 -> Fin 6 -> Int) (hr0 : r 0 0=0) (hr1 : r 1 0=0) (ht0 : t 0 0=0) (ht1 : t 1 0=0) (h : forall i j, synth a b r i j = synth c d t i j) : a=c /\ b=d /\ r=t := by
  have ha := h 0 0
  have hb := h 1 0
  simp [synth,pivot_a,hr0,ht0] at ha
  simp [synth,pivot_b,hr1,ht1] at hb
  subst c
  subst d
  refine And.intro rfl (And.intro rfl ?_)
  funext i j
  have hh := h i j
  unfold synth at hh
  omega
end SignalY.GlueAB