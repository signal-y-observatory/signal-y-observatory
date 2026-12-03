import SignalY.AffineStageGrowth
import AuditTernaryDimension

namespace SignalY.AffineGrowthBasis
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem extend_admitted {n k : Nat} (P : Space n → Prop)
    (ha : ∀ a b, P a → P b → P (fun i => a i+b i))
    (hs : ∀ a (c : Fin 3), P a → P (fun i => c*a i))
    (v : Columns n k) (w : Space n)
    (hv : ∀ x, P (spanMap v x)) (hw : P w) :
    ∀ x, P (spanMap (extend v w) x) := by
  intro x
  have h := ha _ _ (hs w (x 0) hw) (hv (fun j => x j.succ))
  have e : spanMap (extend v w) x = (fun i => x 0 * w i + spanMap v (fun j => x j.succ) i) := by
    funext i
    rw [extend_eval]
    exact congrArg (fun z : Fin 3 => z + spanMap v (fun j => x j.succ) i)
      ((by decide : ∀ a b : Fin 3, a*b=b*a) _ _)
  rw [e]
  exact h

theorem basis_complete {n : Nat} (P : Space n → Prop)
    (ha : ∀ a b, P a → P b → P (fun i => a i+b i))
    (hs : ∀ a (c : Fin 3), P a → P (fun i => c*a i))
    (fuel k : Nat) (hb : n ≤ k+fuel) (v : Columns n k)
    (hi : independent v) (hv : ∀ x, P (spanMap v x)) :
    ∃ (d : Nat) (b : Columns n d), independent b ∧
      (∀ w, P w ↔ ∃ x, spanMap b x = w) := by
  classical
  induction fuel generalizing k with
  | zero =>
    refine ⟨k,v,hi,?_⟩
    intro w
    constructor
    · intro hw
      apply Classical.byContradiction
      intro hn
      have he := (independent_extend v w hi).2 hn
      have hd := independent_dimension _ he
      omega
    · rintro ⟨x,rfl⟩
      exact hv x
  | succ fuel ih =>
    by_cases h : ∀ w, P w → ∃ x, spanMap v x = w
    · exact ⟨k,v,hi,fun w => ⟨h w,by rintro ⟨x,rfl⟩; exact hv x⟩⟩
    · have he : ∃ w, P w ∧ ¬ ∃ x, spanMap v x = w := by
        apply Classical.byContradiction
        intro hn
        apply h
        intro w hw
        apply Classical.byContradiction
        intro hx
        exact hn ⟨w,hw,hx⟩
      obtain ⟨w,hw,hn⟩ := he
      exact ih (k+1) (by omega) (extend v w) ((independent_extend v w hi).2 hn)
        (extend_admitted P ha hs v w hv hw)

#print axioms extend_admitted
#print axioms basis_complete
end SignalY.AffineGrowthBasis

namespace SignalY.AffineGrowthBasis
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem anchored_basis {n : Nat} (s : Word n → Prop) (a : Word n) (ha : s a) :
    ∃ (d : Nat) (v : Columns n d), d ≤ n ∧ independent v ∧
      (∀ b : Word n, Hull s b ↔ ∃ x : Space d,
        word n (fun i => coords n a i + spanMap v x i) = b) := by
  let o := coords n a
  have ho : Hull s (word n o) := by
    change Hull s (word n (coords n a))
    rw [word_coords]
    exact extensive s a ha
  let P : Space n → Prop := Translated (Hull s) o
  have h := (translated_characterization (Hull s) o ho).1 (closed s)
  let v : Columns n 0 := fun _ j => Fin.elim0 j
  have hi : independent v := by
    intro x y _
    funext j
    exact Fin.elim0 j
  have hv : ∀ x, P (spanMap v x) := by
    intro x
    change P (fun _ => 0)
    exact translated_zero (Hull s) o ho
  obtain ⟨d,b,hb,he⟩ := basis_complete P h.1 h.2 n 0 (by omega) v hi hv
  refine ⟨d,b,independent_dimension b hb,hb,?_⟩
  intro w
  constructor
  · intro hw
    let r : Space n := fun i => coords n w i - o i
    have er : (fun i => o i + r i) = coords n w := by
      funext i
      exact (by decide : ∀ p q : Fin 3, p+(q-p)=q) _ _
    have hr : P r := by
      change Hull s (word n (fun i => o i + r i))
      rw [er,word_coords]
      exact hw
    obtain ⟨x,hx⟩ := (he r).1 hr
    refine ⟨x,?_⟩
    change word n (fun i => o i + spanMap b x i) = w
    rw [hx,er,word_coords]
  · rintro ⟨x,hx⟩
    have hp := (he (spanMap b x)).2 ⟨x,rfl⟩
    change Hull s (word n (fun i => o i + spanMap b x i)) at hp
    exact hx ▸ hp

#print axioms anchored_basis
end SignalY.AffineGrowthBasis

namespace SignalY.AffineGrowthBasis
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

def anchoredMap {n d : Nat} (a : Word n) (v : Columns n d) (x : Space d) : Word n :=
  word n (fun i => coords n a i + spanMap v x i)

theorem anchored_injective {n d : Nat} (a : Word n) (v : Columns n d)
    (h : independent v) : Function.Injective (anchoredMap a v) := by
  intro x y e
  apply h
  funext i
  have he := congrFun (congrArg (coords n) e) i
  simp only [anchoredMap,coords_word] at he
  exact (by decide : ∀ a b c : Fin 3, a+b=a+c → b=c) _ _ _ he

theorem anchored_index_count {n : Nat} (s : Word n → Prop) (a : Word n) (ha : s a) :
    ∃ (d : Nat) (l : List (Word n)), d ≤ n ∧ l.Nodup ∧ l.length = 3^d ∧
      (∀ w, w ∈ l ↔ Hull s w) := by
  obtain ⟨d,v,hd,hi,he⟩ := anchored_basis s a ha
  let f : Fin (3^d) → Word n := fun i => anchoredMap a v (indexedSpace d i)
  refine ⟨d,List.ofFn f,hd,?_,List.length_ofFn,?_⟩
  · apply ofFn_distinct
    intro i j e
    have q := anchored_injective a v hi e
    exact (space_roundtrip d i).symm.trans ((congrArg (spaceIndex d) q).trans (space_roundtrip d j))
  · intro w
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i,e⟩
      exact (he w).2 ⟨indexedSpace d i,e⟩
    · intro hw
      obtain ⟨x,hx⟩ := (he w).1 hw
      refine ⟨spaceIndex d x,?_⟩
      change anchoredMap a v (indexedSpace d (spaceIndex d x)) = w
      rw [indexed_roundtrip]
      exact hx
#print axioms anchored_injective
#print axioms anchored_index_count
end SignalY.AffineGrowthBasis

namespace SignalY.AffineGrowthBasis
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineLattice SignalY.AffineStageGrowth
open Tracework.RecursiveGrowth SignalY.Audit.TernaryRule

theorem hullCount_dimension {n : Nat} (s : Word n → Prop) (a : Word n) (ha : s a) :
    ∃ d, d ≤ n ∧ hullCount s = 3^d := by
  classical
  obtain ⟨d,l,hd,hn,hl,he⟩ := anchored_index_count s a ha
  let p : Fin (3^n) → Bool := fun i => @decide (Hull s (decode n i.val)) (Classical.propDecidable _)
  let r := (List.finRange (3^n)).filter p
  let q := l.map CarrierIndex
  have hq : q.Nodup := by
    change (l.map CarrierIndex).Nodup
    clear hl he
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.nodup_cons]
      have h := List.nodup_cons.mp hn
      refine ⟨?_, ih h.2⟩
      intro hm
      obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
      have eq := carrier_index_injective w a he
      exact h.1 (eq ▸ hw)
  have hr : r.Nodup := (List.nodup_finRange _).filter _
  have hmem (i : Fin (3^n)) : i ∈ q ↔ i ∈ r := by
    change i ∈ l.map CarrierIndex ↔ i ∈ (List.finRange (3^n)).filter p
    rw [List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨by simp,?_⟩
      change decide (Hull s (decode n (encode n w))) = true
      rw [recover]
      exact decide_eq_true ((he w).1 hw)
    · rintro ⟨_,hi⟩
      refine ⟨decode n i.val, (he _).2 (of_decide_eq_true hi),?_⟩
      apply Fin.ext
      exact reconstruct n i.val i.isLt
  have e : q.length = r.length := Nat.le_antisymm
    (List.Nodup.length_le_of_subset hq (fun i hi => (hmem i).1 hi))
    (List.Nodup.length_le_of_subset hr (fun i hi => (hmem i).2 hi))
  refine ⟨d,hd,?_⟩
  unfold hullCount
  change (List.finRange (3^n)).countP p = 3^d
  rw [List.countP_eq_length_filter]
  change r.length = 3^d
  rw [← e]
  simpa [q] using hl

theorem iterate_dimension_bound {n : Nat} (s : Word n → Prop) (a : Word n) (ha : s a) :
    ∃ d, d ≤ n ∧ hullCount s = 3^d ∧ Iterate s (3^d - stageCount s 0) = Hull s := by
  obtain ⟨d,hd,hc⟩ := hullCount_dimension s a ha
  refine ⟨d,hd,hc,?_⟩
  rw [← hc]
  exact iterate_relative_bound s
#print axioms hullCount_dimension
#print axioms iterate_dimension_bound
end SignalY.AffineGrowthBasis
