import SignalY.PrimaryCosetHelly

/-! §7.322.3: deletion witnesses in the socle, and directness of their private spaces. -/
namespace SignalY.PrivateTerminalDirections
open SignalY.AffineSections SignalY.NestedAffineFibers
open SignalY.PrimarySocleObservation SignalY.PrimaryCosetHelly
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G] {I : Type v}
local instance : Std.Associative (Carrier.add : G → G → G) := ⟨Carrier.assoc⟩
local instance : Std.Commutative (Carrier.add : G → G → G) := ⟨Carrier.comm⟩

def Faithful (H : I → Subgroup G) := ∀ x, (∀ i, (H i).mem x) → x = Carrier.z
def Private (H : I → Subgroup G) (i : I) (x : G) := ∀ j, j ≠ i → (H j).mem x
def Terminal (p : Nat) (H : I → Subgroup G) (i : I) (x : G) := Private H i x ∧ Socle p x

theorem one_lane_terminal_witness (p : Nat) (hp : Primary p G) (H : I → Subgroup G)
    (faith : Faithful H) (i : I) (x : G) (hx : Private H i x) (hn : x ≠ Carrier.z) :
    ∃ k, Terminal p H i (steps p k x) ∧ ¬ (H i).mem (steps p k x) := by
  obtain ⟨n,killed⟩ := hp x
  obtain ⟨k,_,hpriv,hne,hs⟩ := terminal_witness p n (Private H i)
    (fun y hy j hj => subgroup_multiple (H j) p (hy j hj)) x hx hn killed
  refine ⟨k,⟨hpriv,hs⟩,fun hi => hne (faith _ ?_)⟩
  intro j
  by_cases e : j = i
  · exact e.symm ▸ hi
  · exact hpriv j e

theorem all_membership (H : I → Subgroup G) (i : I) {x : G}
    (h : Private H i x) (hi : (H i).mem x) : ∀ j, (H j).mem x := by
  intro j
  by_cases e : j = i
  · exact e.symm ▸ hi
  · exact h j e

def addBundle (w : I → G) (xs : List I) : G :=
  match xs with
  | [] => Carrier.z
  | i :: is => w i ⋆ₐ addBundle w is

theorem sum_in_subgroup (K : Subgroup G) (w : I → G) (xs : List I)
    (h : ∀ i ∈ xs, K.mem (w i)) : K.mem (addBundle w xs) := by
  induction xs with
  | nil => exact K.zero
  | cons i is ih =>
    exact K.add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem sum_append (w : I → G) (a b : List I) :
    addBundle w (a ++ b) = addBundle w a ⋆ₐ addBundle w b := by
  induction a with
  | nil => simp only [List.nil_append,addBundle]; rw [Carrier.comm,Carrier.rightZero]
  | cons x xs ih => simp only [List.cons_append,addBundle,ih,Carrier.assoc]

/-- Without faithfulness, components vanish only modulo the common kernel. -/
theorem sum_zero_each_in_common (H : I → Subgroup G) (w : I → G) (xs : List I)
    (nodup : xs.Nodup) (priv : ∀ i ∈ xs, Private H i (w i))
    (zero : addBundle w xs = Carrier.z) : ∀ j ∈ xs, ∀ k, (H k).mem (w j) := by
  intro j hj
  obtain ⟨pre,post,he⟩ := List.mem_iff_append.mp hj
  have pair := List.pairwise_append.mp (show (pre ++ j :: post).Nodup from he ▸ nodup)
  have jnotpre : j ∉ pre := fun h => (pair.2.2 j h j (by simp)) rfl
  have jnotpost : j ∉ post := (List.nodup_cons.mp pair.2.1).1
  have hz : w j ⋆ₐ (addBundle w pre ⋆ₐ addBundle w post) = Carrier.z := by
    rw [he,sum_append] at zero
    change addBundle w pre ⋆ₐ (w j ⋆ₐ addBundle w post) = Carrier.z at zero
    exact (by ac_rfl : w j ⋆ₐ (addBundle w pre ⋆ₐ addBundle w post) =
      addBundle w pre ⋆ₐ (w j ⋆ₐ addBundle w post)).trans zero
  have hsum : (H j).mem (addBundle w pre ⋆ₐ addBundle w post) := (H j).add
    (sum_in_subgroup _ w pre (fun k hk =>
      priv k (he.symm ▸ List.mem_append.mpr (Or.inl hk)) j (fun e => jnotpre (e ▸ hk))))
    (sum_in_subgroup _ w post (fun k hk =>
      priv k (he.symm ▸ List.mem_append.mpr (Or.inr (by simp [hk]))) j (fun e => jnotpost (e ▸ hk))))
  have eq : (w j ⋆ₐ (addBundle w pre ⋆ₐ addBundle w post)) ⋆ₐ
      ∼(addBundle w pre ⋆ₐ addBundle w post) = w j := by
    rw [Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
  rw [hz,Carrier.comm Carrier.z _,Carrier.rightZero] at eq
  exact all_membership H j (priv j hj) (eq ▸ (H j).neg hsum)

theorem private_sum_direct (H : I → Subgroup G) (faith : Faithful H)
    (w : I → G) (xs : List I) (nodup : xs.Nodup)
    (priv : ∀ i ∈ xs, Private H i (w i)) (zero : addBundle w xs = Carrier.z) :
    ∀ i ∈ xs, w i = Carrier.z :=
  fun i hi => faith _ (sum_zero_each_in_common H w xs nodup priv zero i hi)

theorem add_neg_unique {a b : G} (h : a ⋆ₐ b = Carrier.z) : b = ∼a := by
  calc
    b = (b ⋆ₐ a) ⋆ₐ ∼a := by rw [Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
    _ = ∼a := by rw [Carrier.comm b a,h,Carrier.comm Carrier.z _,Carrier.rightZero]

theorem diff_add (a b c d : G) :
    diff (a ⋆ₐ b) (c ⋆ₐ d) = diff a c ⋆ₐ diff b d := by
  have hn : ∼(c ⋆ₐ d) = ∼c ⋆ₐ ∼d := by
    symm
    apply add_neg_unique
    calc
      _ = (c ⋆ₐ ∼c) ⋆ₐ (d ⋆ₐ ∼d) := by ac_rfl
      _ = Carrier.z := by rw [Carrier.rightInv,Carrier.rightInv,Carrier.rightZero]
  unfold diff
  rw [hn]
  ac_rfl

theorem zero_diff : diff (Carrier.z : G) Carrier.z = Carrier.z := diff_refl _

theorem bundle_diff (a b : I → G) (xs : List I) :
    addBundle (fun i => diff (a i) (b i)) xs = diff (addBundle a xs) (addBundle b xs) := by
  induction xs with
  | nil => exact zero_diff.symm
  | cons i is ih => simp only [addBundle,ih,diff_add]

theorem multiple_add (n : Nat) (a b : G) :
    multiple n (a ⋆ₐ b) = multiple n a ⋆ₐ multiple n b := by
  induction n with
  | zero => exact (Carrier.rightZero _).symm
  | succ n ih =>
    simp only [multiple,ih]
    ac_rfl

theorem terminal_sum_in_socle (p : Nat) (H : I → Subgroup G) (w : I → G)
    (xs : List I) (h : ∀ i ∈ xs, Terminal p H i (w i)) : Socle p (addBundle w xs) := by
  induction xs with
  | nil => exact multiple_zero p
  | cons i is ih =>
    have htail : multiple p (addBundle w is) = Carrier.z := ih (fun j hj => h j (by simp [hj]))
    have hi : multiple p (w i) = Carrier.z := (h i (by simp)).2
    change multiple p (w i ⋆ₐ addBundle w is) = Carrier.z
    rw [multiple_add,hi,htail,Carrier.rightZero]

theorem private_space_sum_injective (H : Fin m → Subgroup G) (faith : Faithful H) (p : Nat) :
    Function.Injective (fun w : (i : Fin m) → {x : G // Terminal p H i x} =>
      addBundle (fun i => (w i).val) (List.finRange m)) := by
  intro a b eq
  funext i
  apply Subtype.ext
  let d (j : Fin m) := diff (a j).val (b j).val
  have hz : addBundle d (List.finRange m) = Carrier.z := by
    rw [show addBundle d (List.finRange m) =
      diff (addBundle (fun j => (a j).val) (List.finRange m))
        (addBundle (fun j => (b j).val) (List.finRange m)) from bundle_diff _ _ _]
    change addBundle (fun j => (a j).val) (List.finRange m) =
      addBundle (fun j => (b j).val) (List.finRange m) at eq
    rw [eq,diff_refl]
  have hpriv (j : Fin m) : Private H j (d j) :=
    fun k hk => (H k).add ((a j).property.1 k hk) ((H k).neg ((b j).property.1 k hk))
  have hi := private_sum_direct H faith d (List.finRange m) (List.nodup_finRange m)
    (fun j _ => hpriv j) hz i (List.mem_finRange i)
  have e := diff_recovers (a i).val (b i).val
  change diff (a i).val (b i).val = Carrier.z at hi
  rw [hi,Carrier.comm Carrier.z _,Carrier.rightZero] at e
  exact e.symm

def join (H S : Subgroup G) : Subgroup G where
  mem x := ∃ a b, H.mem a ∧ S.mem b ∧ x = a ⋆ₐ b
  zero := ⟨Carrier.z,Carrier.z,H.zero,S.zero,(Carrier.rightZero _).symm⟩
  add := by
    rintro x y ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    exact ⟨a ⋆ₐ c,b ⋆ₐ d,H.add ha hc,S.add hb hd,by ac_rfl⟩
  neg := by
    rintro x ⟨a,b,ha,hb,rfl⟩
    refine ⟨∼a,∼b,H.neg ha,S.neg hb,?_⟩
    symm
    apply add_neg_unique
    calc
      _ = (a ⋆ₐ ∼a) ⋆ₐ (b ⋆ₐ ∼b) := by ac_rfl
      _ = Carrier.z := by rw [Carrier.rightInv,Carrier.rightInv,Carrier.rightZero]

/-- Label all chosen vectors, assign each to a private terminal space, and
supply the span of the other basis vectors of that space as its separator.
This gives the sum-of-dimensions bound using the verified primary rank lemma. -/
theorem total_private_basis_bound {m q p : Nat} (prime : PrimeDivisors p)
    (e : Fin q → Nat) :
    letI := productCarrier p q e (by have := prime.1; omega)
    ∀ (H : I → Subgroup (PrimaryProduct p q e)), Faithful H →
    ∀ (lane : Fin m → I) (x : Fin m → PrimaryProduct p q e)
      (S : Fin m → Subgroup (PrimaryProduct p q e)),
      (∀ i, Terminal p H (lane i) (x i)) →
      (∀ i y, (S i).mem y → Private H (lane i) y) →
      (∀ i, ¬ (S i).mem (x i)) →
      (∀ i j, j ≠ i → lane j = lane i → (S i).mem (x j)) →
      m ≤ q := by
  have hp : 0 < p := by have := prime.1; omega
  letI := productCarrier p q e hp
  intro H faithful lane x S space sepDir excluded siblings
  have exhibit (i : Fin m) : ¬ (join (H (lane i)) (S i)).mem (x i) := by
    rintro ⟨a,b,ha,hb,he⟩
    have ha' : Private H (lane i) a := by
      intro j hj
      have ee : a = diff (x i) b := by
        rw [he]
        unfold diff
        rw [Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
      rw [ee]
      exact (H j).add ((space i).1 j hj) ((H j).neg (sepDir i b hb j hj))
    have hz := faithful a (all_membership H (lane i) ha' ha)
    rw [hz, Carrier.comm Carrier.z _,Carrier.rightZero] at he
    exact excluded i (he.symm ▸ hb)
  let rows (i : Fin m) : PrivateRow (PrimaryProduct p q e) :=
    ⟨x i,join (H (lane i)) (S i),exhibit i⟩
  have off (i j : Fin m) (ne : j ≠ i) : (rows i).direction.mem (x j) := by
    by_cases hl : lane j = lane i
    · exact ⟨Carrier.z,x j,(H (lane i)).zero,siblings i j ne hl,
        by rw [Carrier.comm Carrier.z _,Carrier.rightZero]⟩
    · exact ⟨x j,Carrier.z,(space j).1 _ (Ne.symm hl),(S i).zero,
        (Carrier.rightZero _).symm⟩
  have pw : ((List.finRange m).map rows).Pairwise Cross := List.pairwise_map.mpr
    ((List.nodup_finRange m).imp (fun {i j} ne => ⟨off i j (Ne.symm ne),off j i ne⟩))
  have out := rank_bound p q prime e (List.finRange q) ((List.finRange m).map rows) pw
    (fun _ _ j hn => (hn (List.mem_finRange j)).elim)
  simpa using out

theorem indispensable_observations_le_rank {m q p : Nat} (prime : PrimeDivisors p)
    (e : Fin q → Nat) :
    letI := productCarrier p q e (by have := prime.1; omega)
    ∀ H : Fin m → Subgroup (PrimaryProduct p q e), Faithful H →
      (∀ i, ∃ x, Private H i x ∧ x ≠ Carrier.z) → m ≤ q := by
  have hp : 0 < p := by have := prime.1; omega
  letI := productCarrier p q e hp
  intro H hf h
  classical
  have existsW (i : Fin m) : ∃ x, Terminal p H i x ∧ ¬ (H i).mem x := by
    obtain ⟨x,hx,hne⟩ := h i
    obtain ⟨k,hk,hn⟩ := one_lane_terminal_witness p (mixed_product_is_primary p q e hp) H hf i x hx hne
    exact ⟨steps p k x,hk,hn⟩
  let row (i : Fin m) : PrivateRow (PrimaryProduct p q e) :=
    ⟨Classical.choose (existsW i),H i,(Classical.choose_spec (existsW i)).2⟩
  have off (i j : Fin m) (hij : i ≠ j) := (Classical.choose_spec (existsW j)).1.1 i hij
  have pw : ((List.finRange m).map row).Pairwise Cross := List.pairwise_map.mpr
    ((List.nodup_finRange m).imp (fun {i j} ne => ⟨off i j ne,off j i (Ne.symm ne)⟩))
  have out := rank_bound p q prime e (List.finRange q) ((List.finRange m).map row) pw
    (fun _ _ j hn => (hn (List.mem_finRange j)).elim)
  simpa using out

#print axioms one_lane_terminal_witness
#print axioms terminal_sum_in_socle
#print axioms private_space_sum_injective
#print axioms total_private_basis_bound
#print axioms indispensable_observations_le_rank

end SignalY.PrivateTerminalDirections
