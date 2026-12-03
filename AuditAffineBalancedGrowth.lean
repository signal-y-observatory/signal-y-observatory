import AuditAffineGrowthBasis

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

def shift (a w : Word n) : Space n := fun i => coords n w i - coords n a i

theorem seed_basis_complete {n : Nat} (s : Word n → Prop) (a : Word n)
    (fuel k : Nat) (hb : n ≤ k+fuel) (v : Columns n k)
    (hi : independent v) (hv : ∀ j, ∃ w, s w ∧ (fun i => v i j) = shift a w) :
    ∃ (d : Nat) (b : Columns n d), independent b ∧
      (∀ j, ∃ w, s w ∧ (fun i => b i j) = shift a w) ∧
      (∀ w, s w → ∃ x, spanMap b x = shift a w) := by
  classical
  induction fuel generalizing k with
  | zero =>
    refine ⟨k,v,hi,hv,?_⟩
    intro w hw
    apply Classical.byContradiction
    intro hn
    have he := (independent_extend v (shift a w) hi).2 hn
    have hd := independent_dimension _ he
    omega
  | succ fuel ih =>
    by_cases h : ∀ w, s w → ∃ x, spanMap v x = shift a w
    · exact ⟨k,v,hi,hv,h⟩
    · have he : ∃ w, s w ∧ ¬ ∃ x, spanMap v x = shift a w := by
        apply Classical.byContradiction
        intro hn
        apply h
        intro w hw
        apply Classical.byContradiction
        intro hx
        exact hn ⟨w,hw,hx⟩
      obtain ⟨w,hw,hn⟩ := he
      apply ih (k+1) (by omega) (extend v (shift a w)) ((independent_extend v _ hi).2 hn)
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact ⟨w,hw,rfl⟩
      · exact hv i

theorem seed_basis_exists {n : Nat} (s : Word n → Prop) (a : Word n) :
    ∃ (d : Nat) (b : Columns n d), d ≤ n ∧ independent b ∧
      (∀ j, ∃ w, s w ∧ (fun i => b i j) = shift a w) ∧
      (∀ w, s w → ∃ x, spanMap b x = shift a w) := by
  let v : Columns n 0 := fun _ j => Fin.elim0 j
  have hi : independent v := by
    intro x y _
    funext j
    exact Fin.elim0 j
  have hv : ∀ j, ∃ w, s w ∧ (fun i => v i j) = shift a w := fun j => Fin.elim0 j
  obtain ⟨d,b,hb,hc,he⟩ := seed_basis_complete s a n 0 (by omega) v hi hv
  exact ⟨d,b,independent_dimension b hb,hb,hc,he⟩

#print axioms seed_basis_complete
#print axioms seed_basis_exists
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

def anchorNeg (a x : Word n) : Word n := wordThird a x
def anchorAdd (a x y : Word n) : Word n :=
  wordThird (anchorNeg a x) (anchorNeg a y)

theorem anchor_neg_shift (a x : Word n) :
    shift a (anchorNeg a x) = fun i => 0 - shift a x i := by
  funext i
  unfold shift anchorNeg wordThird
  rw [coords_word]
  exact (by decide : ∀ a x : Fin 3, (a+a-x)-a=0-(x-a)) _ _

theorem anchor_add_shift (a x y : Word n) :
    shift a (anchorAdd a x y) = fun i => shift a x i + shift a y i := by
  funext i
  unfold shift anchorAdd anchorNeg wordThird
  simp only [coords_word]
  exact (by decide : ∀ a x y : Fin 3,
    ((a+a-x)+(a+a-x)-(a+a-y))-a=(x-a)+(y-a)) _ _ _

theorem anchor_neg_stage (s : Word n → Prop) (a x : Word n) (ha : s a)
    (t : Nat) (hx : Iterate s t x) : Iterate s (t+1) (anchorNeg a x) := by
  exact Or.inr ⟨a,x,iterate_extensive s t a ha,hx,rfl⟩

theorem anchor_add_stage (s : Word n → Prop) (a x y : Word n) (ha : s a)
    (t : Nat) (hx : Iterate s t x) (hy : Iterate s t y) :
    Iterate s (t+2) (anchorAdd a x y) := by
  exact Or.inr ⟨anchorNeg a x,anchorNeg a y,
    anchor_neg_stage s a x ha t hx,anchor_neg_stage s a y ha t hy,rfl⟩

theorem scalar_seed_stage (s : Word n → Prop) (a x : Word n) (ha : s a) (hx : s x)
    (c : Fin 3) : ∃ y, Iterate s 1 y ∧ shift a y = fun i => c * shift a x i := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c=0 ∨ c=1 ∨ c=2) c
  rcases hc with rfl | rfl | rfl
  · refine ⟨a,iterate_extensive s 1 a ha,?_⟩
    funext i
    unfold shift
    exact (by decide : ∀ a x : Fin 3, a-a=0*(x-a)) _ _
  · refine ⟨x,iterate_extensive s 1 x hx,?_⟩
    funext i
    exact (by decide : ∀ x : Fin 3, x=1*x) _
  · refine ⟨anchorNeg a x,anchor_neg_stage s a x ha 0 hx,?_⟩
    rw [anchor_neg_shift]
    funext i
    exact (by decide : ∀ x : Fin 3, 0-x=2*x) _

#print axioms anchor_neg_shift
#print axioms anchor_add_shift
#print axioms anchor_neg_stage
#print axioms anchor_add_stage
#print axioms scalar_seed_stage
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

def displacementSum (n : Nat) : List (Space n) → Space n
  | [] => fun _ => 0
  | x::xs => fun i => x i + displacementSum n xs i

theorem displacementSum_append (n : Nat) (l r : List (Space n)) :
    displacementSum n (l++r) = fun i => displacementSum n l i + displacementSum n r i := by
  induction l with
  | nil =>
    funext i
    exact (by decide : ∀ x : Fin 3, x=0+x) _
  | cons x xs ih =>
    funext i
    change x i + displacementSum n (xs++r) i = (x i + displacementSum n xs i) + displacementSum n r i
    rw [ih]
    exact (by decide : ∀ x y z : Fin 3, x+(y+z)=(x+y)+z) _ _ _

theorem balanced_sum_stage (s : Word n → Prop) (a : Word n) (ha : s a)
    (h : Nat) (l : List (Space n)) (hl : l.length ≤ 2^h)
    (hm : ∀ r, r ∈ l → ∃ w, Iterate s 1 w ∧ shift a w = r) :
    ∃ w, Iterate s (1+2*h) w ∧ shift a w = displacementSum n l := by
  induction h generalizing l with
  | zero =>
    cases l with
    | nil =>
      refine ⟨a,iterate_extensive s _ a ha,?_⟩
      funext i
      exact (by decide : ∀ x : Fin 3, x-x=0) _
    | cons x xs =>
      have hx : xs.length = 0 := by change xs.length + 1 ≤ 1 at hl; omega
      have he : xs = [] := List.length_eq_zero_iff.mp hx
      subst xs
      obtain ⟨w,hw,he⟩ := hm x (by simp)
      refine ⟨w,hw,?_⟩
      rw [he]
      funext i
      exact (by decide : ∀ x : Fin 3, x=x+0) _
  | succ h ih =>
    let p := l.take (2^h)
    let q := l.drop (2^h)
    have hp : p.length ≤ 2^h := by simp only [p,List.length_take]; exact Nat.min_le_left _ _
    have hq : q.length ≤ 2^h := by
      simp only [q,List.length_drop]
      rw [Nat.pow_succ] at hl
      omega
    have he : p++q = l := List.take_append_drop _ _
    have hmem : ∀ r, r ∈ p++q → ∃ w, Iterate s 1 w ∧ shift a w = r := by
      rw [he]
      exact hm
    obtain ⟨u,hu,eu⟩ := ih p hp (fun r hr => hmem r (List.mem_append_left _ hr))
    obtain ⟨v,hv,ev⟩ := ih q hq (fun r hr => hmem r (List.mem_append_right _ hr))
    refine ⟨anchorAdd a u v,?_,?_⟩
    · have ht : 1+2*(h+1) = (1+2*h)+2 := by omega
      rw [ht]
      exact anchor_add_stage s a u v ha _ hu hv
    · rw [anchor_add_shift,eu,ev,← displacementSum_append,he]

#print axioms displacementSum_append
#print axioms balanced_sum_stage
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule SignalY.AffineGrowthBasis

theorem seed_span_hull {n d : Nat} (s : Word n → Prop) (a : Word n) (_ha : s a)
    (v : Columns n d)
    (_hc : ∀ j, ∃ w, s w ∧ (fun i => v i j) = shift a w)
    (he : ∀ w, s w → ∃ x, spanMap v x = shift a w) :
    ∀ w, Hull s w → ∃ x, spanMap v x = shift a w := by
  let P : Word n → Prop := fun w => ∃ x, spanMap v x = shift a w
  apply least s P ?_ he
  intro u w hu hw
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hw
  refine ⟨fun j => (0-x j)-y j,?_⟩
  funext i
  rw [span_sub,span_sub]
  have hz := congrFun (span_zero v) i
  change spanMap v (zero d) i = 0 at hz
  change spanMap v (fun j => 0) i = 0 at hz
  have hxi := congrFun hx i
  have hyi := congrFun hy i
  rw [hxi,hyi,hz]
  unfold shift wordThird
  rw [coords_word]
  exact (by decide : ∀ a u w : Fin 3, (0-(u-a))-(w-a)=(u+u-w)-a) _ _ _

end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem sum_ofFn (n d : Nat) (f : Fin d → Space n) (i : Fin n) :
    displacementSum n (List.ofFn f) i = sum3 d (fun j => f j i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.ofFn_succ]
    change f 0 i + displacementSum n (List.ofFn (fun j => f j.succ)) i =
      f 0 i + sum3 d (fun j => f j.succ i)
    rw [ih]

theorem span_enumeration {n d : Nat} (v : Columns n d) (x : Space d) :
    displacementSum n (List.ofFn (fun j => fun i => v i j * x j)) = spanMap v x := by
  funext i
  exact sum_ofFn n d _ i

theorem seed_span_stage {n d : Nat} (s : Word n → Prop) (a : Word n) (ha : s a)
    (v : Columns n d)
    (hc : ∀ j, ∃ w, s w ∧ (fun i => v i j) = shift a w)
    (h : Nat) (hd : d ≤ 2^h) (x : Space d) :
    ∃ w, Iterate s (1+2*h) w ∧ shift a w = spanMap v x := by
  let l := List.ofFn (fun j : Fin d => fun i => v i j * x j)
  have hl : l.length ≤ 2^h := by simpa [l] using hd
  have hm : ∀ r, r ∈ l → ∃ w, Iterate s 1 w ∧ shift a w = r := by
    intro r hr
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hr
    obtain ⟨w,hw,he⟩ := hc j
    obtain ⟨u,hu,eu⟩ := scalar_seed_stage s a w ha hw (x j)
    refine ⟨u,hu,?_⟩
    rw [eu,← hj,← he]
    funext i
    exact (by decide : ∀ x y : Fin 3, x*y=y*x) _ _
  obtain ⟨w,hw,he⟩ := balanced_sum_stage s a ha h l hl hm
  exact ⟨w,hw,he.trans (span_enumeration v x)⟩

theorem seed_logarithmic_bound {n d : Nat} (s : Word n → Prop) (a : Word n) (ha : s a)
    (v : Columns n d)
    (hc : ∀ j, ∃ w, s w ∧ (fun i => v i j) = shift a w)
    (he : ∀ w, s w → ∃ x, spanMap v x = shift a w)
    (h : Nat) (hd : d ≤ 2^h) :
    Iterate s (1+2*h) = Hull s := by
  apply included_antisymm
  · exact iterate_sound s _
  · intro w hw
    obtain ⟨x,hx⟩ := seed_span_hull s a ha v hc he w hw
    obtain ⟨u,hu,eu⟩ := seed_span_stage s a ha v hc h hd x
    have e : shift a u = shift a w := eu.trans hx
    have ec : coords n u = coords n w := by
      funext i
      have ei := congrFun e i
      exact (by decide : ∀ a u w : Fin 3, u-a=w-a → u=w) _ _ _ ei
    have ew : u = w := by
      rw [← word_coords n u,← word_coords n w,ec]
    rw [← ew]
    exact hu

#print axioms seed_span_hull
#print axioms sum_ofFn
#print axioms span_enumeration
#print axioms seed_span_stage
#print axioms seed_logarithmic_bound
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth

def paritySign : Nat → Fin 3
  | 0 => 1
  | t+1 => 0 - paritySign t

theorem parity_sign_square (t : Nat) : paritySign t * paritySign t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (0-paritySign t)*(0-paritySign t)=1
    rw [show (0-paritySign t)*(0-paritySign t)=paritySign t*paritySign t from
      (by decide : ∀ x : Fin 3, (0-x)*(0-x)=x*x) _]
    exact ih

theorem third_shift (a x y : Word n) :
    shift a (wordThird x y) = fun i => 0-(shift a x i+shift a y i) := by
  funext i
  unfold shift wordThird
  rw [coords_word]
  exact (by decide : ∀ a x y : Fin 3, (x+x-y)-a=0-((x-a)+(y-a))) _ _ _

theorem signed_sum_stage (s : Word n → Prop) (a : Word n) (ha : s a)
    (t : Nat) (l : List (Space n)) (hl : l.length ≤ 2^t)
    (hm : ∀ r, r ∈ l → ∃ w, s w ∧ shift a w = r) :
    ∃ w, Iterate s t w ∧ shift a w = fun i => paritySign t * displacementSum n l i := by
  induction t generalizing l with
  | zero =>
    cases l with
    | nil =>
      refine ⟨a,ha,?_⟩
      funext i
      exact (by decide : ∀ x : Fin 3, x-x=1*0) _
    | cons x xs =>
      have hx : xs.length = 0 := by change xs.length + 1 ≤ 1 at hl; omega
      have he : xs = [] := List.length_eq_zero_iff.mp hx
      subst xs
      obtain ⟨w,hw,he⟩ := hm x (by simp)
      refine ⟨w,hw,?_⟩
      rw [he]
      funext i
      exact (by decide : ∀ x : Fin 3, x=1*(x+0)) _
  | succ t ih =>
    let p := l.take (2^t)
    let q := l.drop (2^t)
    have hp : p.length ≤ 2^t := by simp only [p,List.length_take]; exact Nat.min_le_left _ _
    have hq : q.length ≤ 2^t := by
      simp only [q,List.length_drop]
      rw [Nat.pow_succ] at hl
      omega
    have he : p++q = l := List.take_append_drop _ _
    have hmem : ∀ r, r ∈ p++q → ∃ w, s w ∧ shift a w = r := by rw [he]; exact hm
    obtain ⟨u,hu,eu⟩ := ih p hp (fun r hr => hmem r (List.mem_append_left _ hr))
    obtain ⟨v,hv,ev⟩ := ih q hq (fun r hr => hmem r (List.mem_append_right _ hr))
    refine ⟨wordThird u v,Or.inr ⟨u,v,hu,hv,rfl⟩,?_⟩
    rw [third_shift,eu,ev,← he,displacementSum_append]
    funext i
    exact (by decide : ∀ c x y : Fin 3, 0-(c*x+c*y)=(0-c)*(x+y)) _ _ _

#print axioms parity_sign_square
#print axioms third_shift
#print axioms signed_sum_stage
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

def multiplicityBundle {n : Nat} : (d : Nat) → Columns n d → Space d → List (Space n)
  | 0, _, _ => []
  | d+1, v, x =>
    List.replicate (x 0).val (fun i => v i 0) ++
      multiplicityBundle d (fun i j => v i j.succ) (fun j => x j.succ)

theorem replicate_sum (n : Nat) (r : Space n) (c : Fin 3) (i : Fin n) :
    displacementSum n (List.replicate c.val r) i = r i * c := by
  have hc : c=0 ∨ c=1 ∨ c=2 := (by decide : ∀ c : Fin 3, c=0 ∨ c=1 ∨ c=2) c
  rcases hc with rfl | rfl | rfl
  · exact (by decide : ∀ x : Fin 3, 0=x*0) _
  · exact (by decide : ∀ x : Fin 3, x+0=x*1) _
  · exact (by decide : ∀ x : Fin 3, x+(x+0)=x*2) _

theorem multiplicity_length {n : Nat} (d : Nat) (v : Columns n d) (x : Space d) :
    (multiplicityBundle d v x).length ≤ 2*d := by
  induction d with
  | zero => simp [multiplicityBundle]
  | succ d ih =>
    simp only [multiplicityBundle,List.length_append,List.length_replicate]
    have h := ih (fun i j => v i j.succ) (fun j => x j.succ)
    have hc := (x 0).isLt
    omega

theorem multiplicity_eval {n : Nat} (d : Nat) (v : Columns n d) (x : Space d) :
    displacementSum n (multiplicityBundle d v x) = spanMap v x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext i
    simp only [multiplicityBundle,displacementSum_append,replicate_sum,ih]
    rfl

theorem multiplicity_admitted {n : Nat} (s : Word n → Prop) (a : Word n)
    (d : Nat) (v : Columns n d) (x : Space d)
    (hc : ∀ j, ∃ w, s w ∧ (fun i => v i j) = shift a w) :
    ∀ r, r ∈ multiplicityBundle d v x → ∃ w, s w ∧ shift a w = r := by
  induction d with
  | zero => simp [multiplicityBundle]
  | succ d ih =>
    intro r hr
    simp only [multiplicityBundle,List.mem_append] at hr
    rcases hr with hr | hr
    · have er := (List.mem_replicate.mp hr).2
      obtain ⟨w,hw,he⟩ := hc 0
      exact ⟨w,hw,he.symm.trans er.symm⟩
    · exact ih _ _ (fun j => hc j.succ) r hr

#print axioms replicate_sum
#print axioms multiplicity_length
#print axioms multiplicity_eval
#print axioms multiplicity_admitted
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem sharp_span_stage {n d : Nat} (s : Word n → Prop) (a : Word n) (ha : s a)
    (v : Columns n d)
    (hc : ∀ j, ∃ w, s w ∧ (fun i => v i j) = shift a w)
    (t : Nat) (hd : 2*d ≤ 2^t) (x : Space d) :
    ∃ w, Iterate s t w ∧ shift a w = spanMap v x := by
  let y : Space d := fun j => paritySign t * x j
  let l := multiplicityBundle d v y
  have hl : l.length ≤ 2^t := Nat.le_trans (multiplicity_length d v y) hd
  obtain ⟨w,hw,he⟩ := signed_sum_stage s a ha t l hl (multiplicity_admitted s a d v y hc)
  refine ⟨w,hw,?_⟩
  rw [he]
  change (fun i => paritySign t * displacementSum n (multiplicityBundle d v y) i) = spanMap v x
  rw [multiplicity_eval]
  funext i
  change paritySign t * spanMap v (fun j => paritySign t * x j) i = spanMap v x i
  rw [span_scale]
  have hs := parity_sign_square t
  calc
    _ = (paritySign t * paritySign t) * spanMap v x i :=
      (by decide : ∀ c z : Fin 3, c*(c*z)=(c*c)*z) _ _
    _ = _ := by rw [hs]; exact (by decide : ∀ z : Fin 3, 1*z=z) _

theorem sharp_seed_bound {n d : Nat} (s : Word n → Prop) (a : Word n) (ha : s a)
    (v : Columns n d)
    (hc : ∀ j, ∃ w, s w ∧ (fun i => v i j) = shift a w)
    (he : ∀ w, s w → ∃ x, spanMap v x = shift a w)
    (t : Nat) (hd : 2*d ≤ 2^t) : Iterate s t = Hull s := by
  apply included_antisymm
  · exact iterate_sound s _
  · intro w hw
    obtain ⟨x,hx⟩ := seed_span_hull s a ha v hc he w hw
    obtain ⟨u,hu,eu⟩ := sharp_span_stage s a ha v hc t hd x
    have e : shift a u = shift a w := eu.trans hx
    have ec : coords n u = coords n w := by
      funext i
      exact (by decide : ∀ a u w : Fin 3, u-a=w-a → u=w) _ _ _ (congrFun e i)
    have ew : u = w := by rw [← word_coords n u,← word_coords n w,ec]
    rw [← ew]
    exact hu

theorem sharp_ambient_bound {n : Nat} (s : Word n → Prop) (a : Word n) (ha : s a)
    (t : Nat) (ht : 2*n ≤ 2^t) : Iterate s t = Hull s := by
  obtain ⟨d,v,hd,_,hc,he⟩ := seed_basis_exists s a
  exact sharp_seed_bound s a ha v hc he t (by omega)

#print axioms sharp_span_stage
#print axioms sharp_seed_bound
#print axioms sharp_ambient_bound
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth

theorem stage_signed_sum_complete (s : Word n → Prop) (a : Word n)
    (t : Nat) (w : Word n) (hw : Iterate s t w) :
    ∃ l : List (Space n), l.length ≤ 2^t ∧
      (∀ r, r ∈ l → ∃ u, s u ∧ shift a u = r) ∧
      shift a w = fun i => paritySign t * displacementSum n l i := by
  induction t generalizing w with
  | zero =>
    refine ⟨[shift a w],by simp,?_,?_⟩
    · intro r hr
      have e : r = shift a w := by simpa using hr
      exact ⟨w,hw,e.symm⟩
    · funext i
      exact (by decide : ∀ x : Fin 3, x=1*(x+0)) _
  | succ t ih =>
    have hp : ∃ u v, Iterate s t u ∧ Iterate s t v ∧ wordThird u v = w := by
      rcases hw with h | h
      · refine ⟨w,w,h,h,?_⟩
        unfold wordThird
        have e : third (coords n w) (coords n w) = coords n w := by
          funext i
          exact (by decide : ∀ x : Fin 3, x+x-x=x) _
        rw [e,word_coords]
      · exact h
    obtain ⟨u,v,hu,hv,he⟩ := hp
    obtain ⟨p,hp,mp,ep⟩ := ih u hu
    obtain ⟨q,hq,mq,eq⟩ := ih v hv
    refine ⟨p++q,?_,?_,?_⟩
    · rw [List.length_append,Nat.pow_succ]
      omega
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact mp r hr
      · exact mq r hr
    · rw [← he,third_shift,ep,eq,displacementSum_append]
      funext i
      exact (by decide : ∀ c x y : Fin 3, 0-(c*x+c*y)=(0-c)*(x+y)) _ _ _

#print axioms stage_signed_sum_complete
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth

theorem signed_stage_iff (s : Word n → Prop) (a : Word n) (ha : s a)
    (t : Nat) (w : Word n) :
    Iterate s t w ↔ ∃ l : List (Space n), l.length ≤ 2^t ∧
      (∀ r, r ∈ l → ∃ u, s u ∧ shift a u = r) ∧
      shift a w = fun i => paritySign t * displacementSum n l i := by
  constructor
  · exact stage_signed_sum_complete s a t w
  · rintro ⟨l,hl,hm,he⟩
    obtain ⟨u,hu,eu⟩ := signed_sum_stage s a ha t l hl hm
    have e : shift a u = shift a w := eu.trans he.symm
    have ec : coords n u = coords n w := by
      funext i
      exact (by decide : ∀ a u w : Fin 3, u-a=w-a → u=w) _ _ _ (congrFun e i)
    have ew : u = w := by rw [← word_coords n u,← word_coords n w,ec]
    rw [← ew]
    exact hu

#print axioms signed_stage_iff
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth

def ReachWithin (s : Word n → Prop) (a : Word n) (m : Nat) (r : Space n) : Prop :=
  ∃ l : List (Space n), l.length ≤ m ∧
    (∀ q, q ∈ l → ∃ u, s u ∧ shift a u = q) ∧
    displacementSum n l = r

theorem parity_shift_hull (s : Word n → Prop) (a : Word n) (ha : s a)
    (t : Nat) (w : Word n) (hw : Hull s w) :
    ∃ u, Hull s u ∧ shift a u = fun i => paritySign t * shift a w i := by
  have hc : paritySign t = 0 ∨ paritySign t = 1 ∨ paritySign t = 2 :=
    (by decide : ∀ c : Fin 3, c=0 ∨ c=1 ∨ c=2) _
  have hA := extensive s a ha
  rcases hc with h | h | h
  · refine ⟨a,hA,?_⟩
    rw [h]
    funext i
    unfold shift
    exact (by decide : ∀ a w : Fin 3, a-a=0*(w-a)) _ _
  · refine ⟨w,hw,?_⟩
    rw [h]
    funext i
    exact (by decide : ∀ x : Fin 3, x=1*x) _
  · refine ⟨anchorNeg a w,closed s a w hA hw,?_⟩
    rw [anchor_neg_shift,h]
    funext i
    exact (by decide : ∀ x : Fin 3, 0-x=2*x) _

theorem parity_cancel (t : Nat) (r : Space n) :
    (fun i => paritySign t * (paritySign t * r i)) = r := by
  funext i
  calc
    _ = (paritySign t * paritySign t) * r i :=
      (by decide : ∀ c x : Fin 3, c*(c*x)=(c*c)*x) _ _
    _ = _ := by rw [parity_sign_square]; exact (by decide : ∀ x : Fin 3, 1*x=x) _

theorem saturation_reach_iff (s : Word n → Prop) (a : Word n) (ha : s a) (t : Nat) :
    Iterate s t = Hull s ↔
      ∀ w, Hull s w → ReachWithin s a (2^t) (shift a w) := by
  constructor
  · intro hs w hw
    obtain ⟨u,hu,eu⟩ := parity_shift_hull s a ha t w hw
    rw [← hs] at hu
    obtain ⟨l,hl,hm,he⟩ := stage_signed_sum_complete s a t u hu
    refine ⟨l,hl,hm,?_⟩
    have e := congrArg (fun r : Space n => fun i => paritySign t * r i) (he.symm.trans eu)
    rw [parity_cancel,parity_cancel] at e
    exact e
  · intro hr
    apply included_antisymm
    · exact iterate_sound s t
    · intro w hw
      obtain ⟨u,hu,eu⟩ := parity_shift_hull s a ha t w hw
      obtain ⟨l,hl,hm,he⟩ := hr u hu
      apply (signed_stage_iff s a ha t w).2
      refine ⟨l,hl,hm,?_⟩
      rw [he,eu,parity_cancel]

#print axioms parity_shift_hull
#print axioms parity_cancel
#print axioms saturation_reach_iff
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth

def Covers (s : Word n → Prop) (a : Word n) (m : Nat) : Prop :=
  ∀ w, Hull s w → ReachWithin s a m (shift a w)

theorem covers_mono (s : Word n → Prop) (a : Word n) (m k : Nat)
    (hm : m ≤ k) (hc : Covers s a m) : Covers s a k := by
  intro w hw
  obtain ⟨l,hl,ha,he⟩ := hc w hw
  exact ⟨l,Nat.le_trans hl hm,ha,he⟩

theorem least_cover_bounded (s : Word n → Prop) (a : Word n)
    (b : Nat) (hb : Covers s a b) :
    ∃ d, d ≤ b ∧ Covers s a d ∧ ∀ j, j < d → ¬ Covers s a j := by
  classical
  induction b with
  | zero => exact ⟨0,Nat.le_refl _,hb,fun j hj => by omega⟩
  | succ b ih =>
    by_cases h : Covers s a b
    · obtain ⟨d,hd,hc,hm⟩ := ih h
      exact ⟨d,by omega,hc,hm⟩
    · refine ⟨b+1,Nat.le_refl _,hb,?_⟩
      intro j hj hc
      exact h (covers_mono s a j b (by omega) hc)

theorem least_cover_exists (s : Word n → Prop) (a : Word n) (ha : s a) :
    ∃ d, Covers s a d ∧ ∀ j, j < d → ¬ Covers s a j := by
  have h := (saturation_reach_iff s a ha (3^n)).1 (iterate_finite_bound s)
  obtain ⟨d,_,hc,hm⟩ := least_cover_bounded s a (2^(3^n)) h
  exact ⟨d,hc,hm⟩

theorem cover_threshold (s : Word n → Prop) (a : Word n) (d : Nat)
    (hd : Covers s a d) (hm : ∀ j, j < d → ¬ Covers s a j) (m : Nat) :
    Covers s a m ↔ d ≤ m := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact hm m (by omega) h
  · intro h
    exact covers_mono s a d m h hd

theorem exact_horizon_budget (s : Word n → Prop) (a : Word n) (ha : s a)
    (d : Nat) (hd : Covers s a d) (hm : ∀ j, j < d → ¬ Covers s a j) (t : Nat) :
    Iterate s t = Hull s ↔ d ≤ 2^t :=
  (saturation_reach_iff s a ha t).trans (cover_threshold s a d hd hm (2^t))

#print axioms covers_mono
#print axioms least_cover_bounded
#print axioms least_cover_exists
#print axioms cover_threshold
#print axioms exact_horizon_budget
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

def coefficientWeight (d : Nat) (x : Space d) : Nat :=
  (List.ofFn (fun j => (x j).val)).foldr Nat.add 0

theorem weight_bound (d : Nat) (x : Space d) : coefficientWeight d x ≤ 2*d := by
  induction d with
  | zero => first | rfl | exact Nat.le_refl _
  | succ d ih =>
    simp only [coefficientWeight,List.ofFn_succ,List.foldr_cons]
    have h := ih (fun j => x j.succ)
    change coefficientWeight d (fun j => x j.succ) ≤ 2*d at h
    change (x 0).val + coefficientWeight d (fun j => x j.succ) ≤ 2*(d+1)
    have hc := (x 0).isLt
    omega

theorem weight_all_two (d : Nat) : coefficientWeight d (fun _ => 2) = 2*d := by
  induction d with
  | zero => first | rfl | exact Nat.le_refl _
  | succ d ih =>
    simp only [coefficientWeight,List.ofFn_succ,List.foldr_cons]
    change 2 + coefficientWeight d (fun _ => 2) = 2*(d+1)
    rw [ih]
    omega

theorem weight_subadditive (d : Nat) (x y : Space d) :
    coefficientWeight d (fun j => x j+y j) ≤ coefficientWeight d x + coefficientWeight d y := by
  induction d with
  | zero => first | rfl | exact Nat.le_refl _
  | succ d ih =>
    simp only [coefficientWeight,List.ofFn_succ,List.foldr_cons]
    have h := ih (fun j => x j.succ) (fun j => y j.succ)
    change coefficientWeight d (fun j => x j.succ+y j.succ) ≤
      coefficientWeight d (fun j => x j.succ) + coefficientWeight d (fun j => y j.succ) at h
    change (x 0+y 0).val + coefficientWeight d (fun j => x j.succ+y j.succ) ≤
      (x 0).val + coefficientWeight d (fun j => x j.succ) +
      ((y 0).val + coefficientWeight d (fun j => y j.succ))
    have hc := (by decide : ∀ a b : Fin 3, (a+b).val ≤ a.val+b.val) (x 0) (y 0)
    omega

#print axioms weight_bound
#print axioms weight_all_two
#print axioms weight_subadditive
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem weight_zero (d : Nat) : coefficientWeight d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [coefficientWeight,List.ofFn_succ,List.foldr_cons]
    change 0 + coefficientWeight d (fun _ => 0) = 0
    rw [ih]

theorem weight_bundle (d : Nat) (l : List (Space d))
    (h : ∀ x, x ∈ l → coefficientWeight d x ≤ 1) :
    coefficientWeight d (displacementSum d l) ≤ l.length := by
  induction l with
  | nil =>
    change coefficientWeight d (fun _ => 0) ≤ 0
    rw [weight_zero]
    exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hb := weight_subadditive d x (displacementSum d xs)
    change coefficientWeight d (fun j => x j + displacementSum d xs j) ≤ xs.length + 1
    omega

#print axioms weight_zero
#print axioms weight_bundle
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem span_add_bundle {n d : Nat} (v : Columns n d) (x y : Space d) :
    spanMap v (fun j => x j+y j) = fun i => spanMap v x i+spanMap v y i := by
  have e : (fun j => x j+y j) = (fun j => x j-(0-y j)) := by
    funext j
    exact (by decide : ∀ x y : Fin 3, x+y=x-(0-y)) _ _
  rw [e]
  funext i
  rw [span_sub,span_sub]
  have hz := congrFun (span_zero v) i
  change spanMap v (fun _ => 0) i = 0 at hz
  rw [hz]
  exact (by decide : ∀ x y : Fin 3, x-(0-y)=x+y) _ _

theorem lift_weighted_bundle {n d : Nat} (v : Columns n d) (l : List (Space n))
    (h : ∀ r, r ∈ l → ∃ x : Space d, coefficientWeight d x ≤ 1 ∧ spanMap v x = r) :
    ∃ x : Space d, coefficientWeight d x ≤ l.length ∧
      spanMap v x = displacementSum n l := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0,?_,span_zero v⟩
    rw [weight_zero]
    exact Nat.le_refl _
  | cons r rs ih =>
    obtain ⟨x,hx,ex⟩ := h r (by simp)
    obtain ⟨y,hy,ey⟩ := ih (fun q hq => h q (List.mem_cons_of_mem r hq))
    refine ⟨fun j => x j+y j,?_,?_⟩
    · have hb := weight_subadditive d x y
      change coefficientWeight d (fun j => x j+y j) ≤ rs.length+1
      omega
    · rw [span_add_bundle,ex,ey]
      rfl

theorem independent_occurrence_lower {n d : Nat} (v : Columns n d)
    (hi : independent v) (l : List (Space n))
    (h : ∀ r, r ∈ l → ∃ x : Space d, coefficientWeight d x ≤ 1 ∧ spanMap v x = r)
    (he : displacementSum n l = spanMap v (fun _ => 2)) :
    2*d ≤ l.length := by
  obtain ⟨x,hx,ex⟩ := lift_weighted_bundle v l h
  have e : x = (fun _ => 2) := hi (ex.trans he)
  rw [e,weight_all_two] at hx
  exact hx

#print axioms span_add_bundle
#print axioms lift_weighted_bundle
#print axioms independent_occurrence_lower
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem weight_unit (d : Nat) (j : Fin d) : coefficientWeight d (basis j) = 1 := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · have e : (fun i : Fin d => basis (0 : Fin (d+1)) i.succ) = (fun _ => 0) := by
        funext i
        simp [basis,Fin.succ_ne_zero]
      simp only [coefficientWeight,List.ofFn_succ,List.foldr_cons]
      change (basis (0 : Fin (d+1)) 0).val + coefficientWeight d (fun i => basis (0 : Fin (d+1)) i.succ) = 1
      rw [e,weight_zero]
      rfl
    · have e : (fun i : Fin d => basis k.succ i.succ) = basis k := by
        funext i
        simp [basis]
      simp only [coefficientWeight,List.ofFn_succ,List.foldr_cons]
      change (basis k.succ 0).val + coefficientWeight d (fun i => basis k.succ i.succ) = 1
      rw [e,ih k]
      have h : basis k.succ 0 = 0 := by simp [basis,Ne.symm (Fin.succ_ne_zero k)]
      rw [h]
      rfl

theorem span_unit {n d : Nat} (v : Columns n d) (j : Fin d) :
    spanMap v (basis j) = fun i => v i j := by
  funext i
  unfold spanMap
  have e : (fun k => v i k * basis j k) = (fun k => if k=j then v i j else 0) := by
    funext k
    by_cases h : k=j
    · subst k
      simp only [basis]
      exact (by decide : ∀ x : Fin 3, x*1=x) _
    · simp only [basis,ite_eq_right h]
      exact (by decide : ∀ x : Fin 3, x*0=0) _
  rw [e,sum_single]

theorem minimal_seed_weight {n d : Nat} (s : Word n → Prop) (a : Word n)
    (v : Columns n d)
    (hs : ∀ w, s w → w = a ∨ ∃ j, shift a w = fun i => v i j)
    (w : Word n) (hw : s w) :
    ∃ x : Space d, coefficientWeight d x ≤ 1 ∧ spanMap v x = shift a w := by
  rcases hs w hw with rfl | ⟨j,hj⟩
  · refine ⟨fun _ => 0,?_,?_⟩
    · rw [weight_zero]; decide
    · rw [show (fun _ : Fin d => (0 : Fin 3)) = zero d from rfl,span_zero]
      funext i
      exact (by decide : ∀ x : Fin 3, 0=x-x) _
  · refine ⟨basis j,?_,?_⟩
    · rw [weight_unit]; exact Nat.le_refl _
    · rw [span_unit,hj]

#print axioms weight_unit
#print axioms span_unit
#print axioms minimal_seed_weight
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem minimal_seed_exact {n d : Nat} (s : Word n → Prop) (a : Word n) (ha : s a)
    (v : Columns n d) (hi : independent v)
    (hc : ∀ j, ∃ w, s w ∧ (fun i => v i j) = shift a w)
    (hs : ∀ w, s w → w = a ∨ ∃ j, shift a w = fun i => v i j)
    (t : Nat) : Iterate s t = Hull s ↔ 2*d ≤ 2^t := by
  constructor
  · intro ht
    obtain ⟨u,hu,eu⟩ := sharp_span_stage s a ha v hc (2*d) (by
      have h : ∀ k : Nat, k ≤ 2^k := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          rw [Nat.pow_succ]
          have hp : 0 < 2^k := Nat.pow_pos (by decide)
          omega
      exact h _) (fun _ => 2)
    have hh := iterate_sound s _ u hu
    obtain ⟨l,hl,hm,he⟩ := (saturation_reach_iff s a ha t).1 ht u hh
    have hmem : ∀ r, r ∈ l → ∃ x : Space d, coefficientWeight d x ≤ 1 ∧ spanMap v x = r := by
      intro r hr
      obtain ⟨w,hw,ew⟩ := hm r hr
      obtain ⟨x,hx,ex⟩ := minimal_seed_weight s a v hs w hw
      exact ⟨x,hx,ex.trans ew⟩
    exact Nat.le_trans (independent_occurrence_lower v hi l hmem (he.trans eu)) hl
  · intro ht
    apply sharp_seed_bound s a ha v hc ?_ t ht
    intro w hw
    obtain ⟨x,_,hx⟩ := minimal_seed_weight s a v hs w hw
    exact ⟨x,hx⟩

#print axioms minimal_seed_exact
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth SignalY.AffineProjection SignalY.CylinderConnection
open Tracework.RecursiveGrowth

def restrictShift (n k : Nat) (r : Space (k+n)) : Space n :=
  fun i => r ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left n k)⟩

theorem shift_project (n k : Nat) (a w : Word (k+n)) :
    restrictShift n k (shift a w) = shift (truncate n k a) (truncate n k w) := by
  funext i
  unfold restrictShift shift
  rw [coord_parent,coord_parent]
  rfl

theorem sum_project (n k : Nat) (l : List (Space (k+n))) :
    displacementSum n (l.map (restrictShift n k)) =
      restrictShift n k (displacementSum (k+n) l) := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,displacementSum]
    rw [show (fun i => restrictShift n k r i + displacementSum n (List.map (restrictShift n k) rs) i) =
      (fun i => restrictShift n k r i + restrictShift n k (displacementSum (k+n) rs) i) from by rw [ih]]
    rfl

theorem reach_project (n k : Nat) (s : Word (k+n) → Prop) (a : Word (k+n))
    (m : Nat) (r : Space (k+n)) (h : ReachWithin s a m r) :
    ReachWithin (Image n k s) (truncate n k a) m (restrictShift n k r) := by
  obtain ⟨l,hl,hm,he⟩ := h
  refine ⟨l.map (restrictShift n k),by simpa using hl,?_,?_⟩
  · intro q hq
    obtain ⟨u,hu,eu⟩ := List.mem_map.mp hq
    obtain ⟨w,hw,ew⟩ := hm u hu
    exact ⟨truncate n k w,⟨w,hw,rfl⟩,by rw [← shift_project,ew,eu]⟩
  · rw [sum_project,he]

theorem covers_project (n k : Nat) (s : Word (k+n) → Prop) (a : Word (k+n))
    (m : Nat) (h : Covers s a m) :
    Covers (Image n k s) (truncate n k a) m := by
  intro p hp
  obtain ⟨w,hw,he⟩ := (hull_projection n k s p).2 hp
  have hr := reach_project n k s a m (shift a w) (h w hw)
  rw [shift_project,he] at hr
  exact hr

theorem least_budget_project (n k : Nat) (s : Word (k+n) → Prop) (a : Word (k+n))
    (m q : Nat) (hm : Covers s a m)
    (hq : Covers (Image n k s) (truncate n k a) q)
    (hmin : ∀ j, j < q → ¬ Covers (Image n k s) (truncate n k a) j) :
    q ≤ m :=
  (cover_threshold (Image n k s) (truncate n k a) q hq hmin m).1
    (covers_project n k s a m hm)

#print axioms shift_project
#print axioms sum_project
#print axioms reach_project
#print axioms covers_project
#print axioms least_budget_project
end SignalY.AffineBalancedGrowth

namespace SignalY.AffineBalancedGrowth
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth SignalY.AffineProjection SignalY.CylinderConnection

theorem projected_horizon_le (n k : Nat) (s : Word (k+n) → Prop)
    (t u : Nat) (ht : Iterate s t = Hull s)
    (hmin : ∀ j, j < u → Iterate (Image n k s) j ≠ Hull (Image n k s)) :
    u ≤ t := by
  apply Classical.byContradiction
  intro hn
  exact hmin t (by omega) (iterate_hull_projected s t ht)

theorem residue_saturation_iff (n k : Nat) (s : Word (k+n) → Prop) (t : Nat) :
    (∀ p : Word n, ResidueImage n k (Iterate s t) (encode n p) ↔
      ResidueImage n k (Hull s) (encode n p)) ↔
      Iterate (Image n k s) t = Hull (Image n k s) := by
  constructor
  · intro h
    funext p
    exact propext ((iterate_residue n k s t p).symm.trans ((h p).trans (hull_residue n k s p)))
  · intro h p
    exact (iterate_residue n k s t p).trans (by rw [h]; exact (hull_residue n k s p).symm)

theorem residue_budget_threshold (n k : Nat) (s : Word (k+n) → Prop) (a : Word (k+n))
    (ha : s a) (q t : Nat)
    (hq : Covers (Image n k s) (truncate n k a) q)
    (hm : ∀ j, j < q → ¬ Covers (Image n k s) (truncate n k a) j) :
    (∀ p : Word n, ResidueImage n k (Iterate s t) (encode n p) ↔
      ResidueImage n k (Hull s) (encode n p)) ↔ q ≤ 2^t := by
  exact (residue_saturation_iff n k s t).trans
    (exact_horizon_budget (Image n k s) (truncate n k a) ⟨a,ha,rfl⟩ q hq hm t)

#print axioms projected_horizon_le
#print axioms residue_saturation_iff
#print axioms residue_budget_threshold
end SignalY.AffineBalancedGrowth
