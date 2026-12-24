import AffineCoverRankTwo
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel

/-! The affine partition question has a different goal from exact cover:
find one larger witnessed flat in a selected half. Uniform parallelism
suffices for two disjoint cells to join. Different directions do not. -/
namespace SignalY.AffinePartition
open Finset
open SignalY.AffineCover
noncomputable section

def affineOfDim {n : ℕ} (d : ℕ) (S : Finset (V n)) : Prop :=
  S.card = 2^d ∧ ∀ x y z : V n, x ∈ S → y ∈ S → z ∈ S → x+y+z ∈ S

theorem binary_add_self {n : ℕ} (v : V n) : v+v=0 := by
  funext i
  exact CharTwo.add_self_eq_zero (v i)

theorem binary_displacement {n : ℕ} (x y : V n) : x-y=x+y := by
  funext i
  exact CharTwo.sub_eq_add (x i) (y i)

/-- Reuse the exact original flat gate, not only its cardinality. -/
theorem affine_dim_iff {n d : ℕ} (hd : d ≤ n) (S : Finset (V n)) :
    affineOfDim d S ↔ S ∈ affineFlats n (n-d) := by
  rw [flat_iff_card_and_displacements,show n-(n-d)=d by omega]
  constructor
  · rintro ⟨hc,hcl⟩
    exact ⟨hc,fun a ha b hb c hc' => by
      rw [binary_displacement a b]; exact hcl a b c ha hb hc'⟩
  · rintro ⟨hc,hcl⟩
    exact ⟨hc,fun a b c ha hb hc' => by
      rw [← binary_displacement a b]; exact hcl a ha b hb c hc'⟩

def shift {n : ℕ} (S : Finset (V n)) (v : V n) : Finset (V n) :=
  S.image (fun x => x+v)

theorem shift_union_member {n : ℕ} (S : Finset (V n)) (v x : V n) :
    x ∈ S ∪ shift S v ↔ ∃ a ∈ S, x = a ∨ x = a+v := by
  classical
  rw [mem_union,shift,mem_image]
  constructor
  · rintro (hx | ⟨a,ha,rfl⟩)
    · exact ⟨x,hx,Or.inl rfl⟩
    · exact ⟨a,ha,Or.inr rfl⟩
  · rintro ⟨a,ha,rfl | rfl⟩
    · exact Or.inl ha
    · exact Or.inr ⟨a,ha,rfl⟩

theorem parallel_pair_doubles {n d : ℕ} (S : Finset (V n)) (v : V n)
    (hS : affineOfDim d S) (hdisj : Disjoint S (shift S v)) :
    affineOfDim (d+1) (S ∪ shift S v) := by
  classical
  obtain ⟨hc,hcl⟩ := hS
  constructor
  · rw [card_union_of_disjoint hdisj,shift,card_image_of_injective _ (add_left_injective v),hc,pow_succ]
    omega
  · intro x y z hx hy hz
    obtain ⟨a,ha,ha'⟩ := (shift_union_member S v x).mp hx
    obtain ⟨b,hb,hb'⟩ := (shift_union_member S v y).mp hy
    obtain ⟨c,hc,hc'⟩ := (shift_union_member S v z).mp hz
    apply (shift_union_member S v _).mpr
    refine ⟨a+b+c,hcl a b c ha hb hc,?_⟩
    have hv : v+v=0 := binary_add_self v
    have hcancel (w : V n) : w+v+v=w := by rw [add_assoc,hv,add_zero]
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
      rcases hc' with hc' | hc' <;> rw [ha',hb',hc']
    all_goals first
      | (left; abel1)
      | (right; abel1)
      | (left; exact Eq.trans (by abel1) (hcancel (a+b+c)))
      | (right; exact Eq.trans (by abel1) (hcancel (a+b+c+v)))


/-- A common direction and two actual anchors identify the second cell
as a translation of the first; no new points are invented. -/
theorem same_direction_shift {n : ℕ} (S T : Finset (V n))
    (A B : AffineSubspace (ZMod 2) (V n)) (x y : V n)
    (hS : (S : Set (V n)) = (A : Set (V n)))
    (hT : (T : Set (V n)) = (B : Set (V n)))
    (hx : x ∈ A) (hy : y ∈ B) (hD : A.direction = B.direction) :
    T = shift S (y-x) := by
  classical
  ext z
  rw [shift,mem_image]
  constructor
  · intro hz
    have hzB : z ∈ B := by change z ∈ (B : Set (V n)); rw [← hT]; exact hz
    have hdir := AffineSubspace.vsub_mem_direction hzB hy
    rw [← hD] at hdir
    have hA := AffineSubspace.vadd_mem_of_mem_direction hdir hx
    refine ⟨z-y+x,?_,by abel⟩
    change z-y+x ∈ (S : Set (V n))
    rw [hS]
    exact hA
  · rintro ⟨a,ha,rfl⟩
    have haA : a ∈ A := by change a ∈ (A : Set (V n)); rw [← hS]; exact ha
    have hdir := AffineSubspace.vsub_mem_direction haA hx
    rw [hD] at hdir
    have hB := AffineSubspace.vadd_mem_of_mem_direction hdir hy
    change a+(y-x) ∈ (T : Set (V n))
    rw [hT]
    have he : a+(y-x) = (a-x)+y := by abel
    rw [he]
    exact hB

theorem pair_inside_selected {n d : ℕ} (H : Finset (Finset (V n)))
    (S T : Finset (V n)) (v : V n)
    (hS : S ∈ H) (hT : T ∈ H) (hDim : affineOfDim d S)
    (hshift : T = shift S v) (hdisj : Disjoint S T) :
    ∃ U : Finset (V n), affineOfDim (d+1) U ∧ U ⊆ H.biUnion id := by
  refine ⟨S ∪ T,?_,?_⟩
  · rw [hshift] at hdisj ⊢
    exact parallel_pair_doubles S v hDim hdisj
  · intro x hx
    rcases mem_union.mp hx with hs | ht
    · exact mem_biUnion.mpr ⟨S,hS,hs⟩
    · exact mem_biUnion.mpr ⟨T,hT,ht⟩

/-- A selected family of at least two mutually parallel disjoint d-flats
always admits a (d+1)-flat. This is not the unrestricted partition claim. -/
theorem parallel_family_larger {n d : ℕ} (H : Finset (Finset (V n)))
    (hcard : 2 ≤ H.card) (hDim : ∀ S ∈ H, affineOfDim d S)
    (hdisj : ∀ S ∈ H, ∀ T ∈ H, S ≠ T → Disjoint S T)
    (hparallel : ∀ S ∈ H, ∀ T ∈ H, ∃ v : V n, T = shift S v) :
    ∃ U : Finset (V n), affineOfDim (d+1) U ∧ U ⊆ H.biUnion id := by
  classical
  obtain ⟨P,hPH,hP⟩ := exists_subset_card_eq hcard
  obtain ⟨S,T,hne,rfl⟩ := card_eq_two.mp hP
  have hs : S ∈ H := hPH (by simp)
  have ht : T ∈ H := hPH (by simp)
  obtain ⟨v,hv⟩ := hparallel S hs T ht
  exact pair_inside_selected H S T v hs ht (hDim S hs) hv (hdisj S hs T ht hne)

/-- In a partition of at least four cells, a selected half contains at least
two cells. With a common direction, those two already achieve the goal. -/
theorem parallel_half_larger {n d : ℕ} (hd : d+2 ≤ n)
    (B H : Finset (Finset (V n))) (hBc : B.card = 2^(n-d))
    (hH : H ⊆ B) (hHalf : 2*H.card = B.card)
    (hDim : ∀ S ∈ B, affineOfDim d S)
    (hdisj : ∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T)
    (hparallel : ∀ S ∈ B, ∀ T ∈ B, ∃ v : V n, T = shift S v) :
    ∃ U : Finset (V n), affineOfDim (d+1) U ∧ U ⊆ H.biUnion id := by
  have hc : 4 ≤ B.card := by
    rw [hBc]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ n-d)
  exact parallel_family_larger H (by omega)
    (fun S hS => hDim S (hH hS))
    (fun S hS T hT => hdisj S (hH hS) T (hH hT))
    (fun S hS T hT => hparallel S (hH hS) T (hH hT))

end
end SignalY.AffinePartition

#print axioms SignalY.AffinePartition.binary_add_self
#print axioms SignalY.AffinePartition.binary_displacement
#print axioms SignalY.AffinePartition.affine_dim_iff
#print axioms SignalY.AffinePartition.shift_union_member
#print axioms SignalY.AffinePartition.parallel_pair_doubles
#print axioms SignalY.AffinePartition.same_direction_shift
#print axioms SignalY.AffinePartition.pair_inside_selected
#print axioms SignalY.AffinePartition.parallel_family_larger

#print axioms SignalY.AffinePartition.parallel_half_larger
