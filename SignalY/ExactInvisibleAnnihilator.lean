import SignalY.PenultimateCorrespondence

/-! §7.325.1: the two-sided annihilator in the invisible ring. -/
namespace SignalY.ExactInvisibleAnnihilator
open SignalY.AffineSections SignalY.PrimarySocleObservation SignalY.SocleAutomorphismLift
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.UniformMaximalExponent SignalY.UniqueMaximalExponent
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]

def Ann (p : Nat) (c : Observation G G) :=
  KillsLevel p 1 c ∧ ∀ n : Observation G G, KillsLevel p 1 n →
    ∀ x, c.map (n.map x) = Carrier.z ∧ n.map (c.map x) = Carrier.z

theorem ann_terminal {p : Nat} {c : Observation G G} (h : Ann p c) :
    ImageBound p 1 c :=
  fun x => (h.2 (timesP p) (fun _ hx => hx) x).2

theorem trivial_ann (p : Nat) (all : ∀ x : G, Killed p 1 x) (c : Observation G G) :
    Ann p c ↔ ∀ x, c.map x = Carrier.z := by
  constructor
  · exact fun h x => h.1 x (all x)
  · intro h
    exact ⟨fun x _ => h x,fun n _ x => ⟨h _,(congrArg n.map (h x)).trans n.mapZero⟩⟩

section Coordinates
variable (p q : Nat) [BigBase p] (e : Fin q → Nat)
local notation "hp" => BigBase.gt (p := p)
local notation "hpos" => Nat.zero_lt_of_lt hp
local instance : Carrier (PrimaryProduct p q e) := productCarrier p q e hpos
local notation "O" => PrimaryProduct p q e

def TerminalMatrix (a : Nat) (c : Entries p q e) : Prop :=
  (∀ i j, p^(e i+1) ∣ (c i j).val*p) ∧
  ∀ i j, e j+1 < a → (c i j).val=0

def entriesOf (c : Observation O O) : Entries p q e :=
  fun i j => c.map (ambientUnit p q hp e j) i

theorem entries_exact (c : Observation O O) :
    Valid (entriesOf p q e c) ∧
    ∀ x, matrixAction p q e hpos (entriesOf p q e c) x = c.map x := by
  obtain ⟨m,hm,rep,_⟩ := every_endomorphism_has_unique_entries p q hp e c
  have eq : m = entriesOf p q e c := by
    funext i j
    have h := congrArg (fun x : O => x i) (rep (ambientUnit p q hp e j))
    rw [entry_from_unit] at h
    exact h
  simpa [eq] using And.intro hm rep

omit [BigBase p] in
theorem terminal_matrix_valid (a : Nat) (c : Entries p q e)
    (hc : TerminalMatrix p q e a c) : Valid c := by
  intro i j
  rw [show p^(e j+1)=p*p^e j by rw [Nat.pow_succ,Nat.mul_comm],← Nat.mul_assoc]
  exact Nat.dvd_mul_right_of_dvd (hc.1 i j) _

omit [BigBase p] in
theorem terminal_matrix_invisible (a : Nat) (ha : 2 ≤ a) (c : Entries p q e)
    (hc : TerminalMatrix p q e a c) : VanishEntries c := by
  intro i j
  by_cases hj : e j+1 < a
  · simp [hc.2 i j hj]
  · have h : 1 ≤ e j := by omega
    exact Nat.dvd_trans (hc.1 i j)
      (Nat.mul_dvd_mul_left _ (by simpa using Nat.pow_dvd_pow p h))

theorem terminal_matrix_image (a : Nat) (c : Entries p q e)
    (hc : TerminalMatrix p q e a c) :
    ImageBound p 1 (matrixObservation p q e hpos c (terminal_matrix_valid p q e a c hc)) := by
  let f := matrixObservation p q e hpos c (terminal_matrix_valid p q e a c hc)
  intro x
  change multiple p (f.map x) = Carrier.z
  funext i
  apply Fin.ext
  rw [product_multiple]
  change p*(rowSum (List.finRange q) (fun j => (c i j).val*(x j).val)%p^(e i+1))%p^(e i+1)=0
  rw [Nat.mul_mod_mod,← rowSum_mul, Nat.mod_eq_zero_of_dvd]
  induction List.finRange q with
  | nil => exact Nat.dvd_zero _
  | cons j js ih =>
    change _ ∣ p*((c i j).val*(x j).val) + rowSum js (fun j => p*((c i j).val*(x j).val))
    apply Nat.dvd_add _ ih
    rw [← Nat.mul_assoc,Nat.mul_comm p]
    exact Nat.dvd_mul_right_of_dvd (hc.1 i j) _

theorem terminal_matrix_ann (a : Nat) (ha : 2 ≤ a) (upper : ∀ j, e j+1 ≤ a)
    (c : Entries p q e) (hc : TerminalMatrix p q e a c) :
    Ann p (matrixObservation p q e hpos c (terminal_matrix_valid p q e a c hc)) := by
  let f := matrixObservation p q e hpos c (terminal_matrix_valid p q e a c hc)
  refine ⟨(invisible_iff_matrix_entries p q hp e c _).2
    (terminal_matrix_invisible p q e a ha c hc), fun n hn x => ⟨?_,hn _ (terminal_matrix_image p q e a c hc x)⟩⟩
  have killed := mixed_uniform_exponent p q e hpos a upper x
  have image := (lowering_iff p 1 n).1 hn a x killed
  funext i
  apply Fin.ext
  change rowSum (List.finRange q) (fun j => (c i j).val*(n.map x j).val)%p^(e i+1)=0
  rw [rowSum_mod _ _ _ (fun _ => 0),rowSum_zero]
  · exact Nat.zero_mod _
  · simp
  · intro j _
    by_cases short : e j+1 < a
    · simp [hc.2 i j short]
    · have tall : e j+1=a := by have hh := upper j; omega
      have div := (killed_coordinate p q hpos e (a-1) (n.map x)).1 image j
      unfold levelColumn at div
      rw [show e j+1-(a-1)=1 by omega,Nat.pow_one] at div
      obtain ⟨y,hy⟩ := div
      rw [hy,← Nat.mul_assoc,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (hc.1 i j) _),Nat.zero_mod]

theorem jump_on_origin (j m : Fin q) (le : e j+1 ≤ e m) :
    (jump p q e j m le).map (ambientUnit p q hp e m) = ambientUnit p q hp e j := by
  funext i
  apply Fin.ext
  rw [jump_map,value_ambientUnit,value_ambientUnit,ite_eq_left rfl]
  split
  · apply Nat.mod_eq_of_lt
    simpa using Nat.pow_lt_pow_right hp (show 0 < e i+1 by omega)
  · rfl

theorem ann_iff_entries (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) (c : Observation O O) :
    Ann p c ↔ TerminalMatrix p q e a (entriesOf p q e c) := by
  constructor
  · intro h
    constructor
    · intro i j
      have hx := ann_terminal h (ambientUnit p q hp e j)
      have hi := congrArg (fun x : O => (x i).val) hx
      change (multiple p (c.map (ambientUnit p q hp e j)) i).val = 0 at hi
      rw [product_multiple,Nat.mul_comm] at hi
      exact Nat.dvd_of_mod_eq_zero hi
    · intro i j hj
      have le : e j+1 ≤ e m := by omega
      have hz := (h.2 (jump p q e j m le) (jump_invisible p q e j m le)
        (ambientUnit p q hp e m)).1
      rw [jump_on_origin] at hz
      exact congrArg (fun x : O => (x i).val) hz
  · intro h
    let d := matrixObservation p q e hpos (entriesOf p q e c) (terminal_matrix_valid p q e a _ h)
    have hd := terminal_matrix_ann p q e a ha upper _ h
    have eq : d.map = c.map := funext (entries_exact p q e c).2
    unfold Ann KillsLevel at *
    rwa [← eq]

def activeDepth (a : Nat) (j : Fin q) := if e j+1<a then 0 else 1
def maxSourceCount (a : Nat) := sumDepth (activeDepth q e a)
abbrev Digits (a : Nat) := (i j : Fin q) → Fin (p^(activeDepth q e a j))

theorem count_const (n c : Nat) : sumDepth (fun _ : Fin n => c) = n*c := by
  induction n with
  | zero => simp [sumDepth]
  | succ n ih =>
    change c+sumDepth (fun _ : Fin n => c) = (n+1)*c
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

def digitsCodec (a : Nat) : FiniteCodec (Digits p q e a) (p^(q*maxSourceCount q e a)) := by
  let row : FiniteCodec ((j : Fin q) → Fin (p^(activeDepth q e a j))) (p^(maxSourceCount q e a)) := powerCodec p hpos q (activeDepth q e a)
  let out := powerCodec p hpos q (fun _ => maxSourceCount q e a)
  rw [← count_const q (maxSourceCount q e a)]
  refine ⟨fun v => out.encode (fun i => row.encode (v i)),
    fun h i => row.decode (out.decode h i),?_,?_⟩
  · intro v
    funext i
    rw [out.left,row.left]
  · intro h
    have eq : (fun i => row.encode (row.decode (out.decode h i))) = out.decode h :=
      funext (fun i => row.right _)
    exact (congrArg out.encode eq).trans (out.right h)

def pack (a : Nat) (d : Digits p q e a) : Entries p q e := fun i j =>
  ⟨p^e i*(d i j).val, by
    have le : activeDepth q e a j ≤ 1 := by unfold activeDepth; split <;> omega
    have h := Nat.lt_of_lt_of_le (d i j).isLt (Nat.pow_le_pow_right hpos le)
    have m := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (n:=e i) hpos)
    rw [← Nat.pow_add] at m
    exact m⟩

theorem pack_terminal (a : Nat) (d : Digits p q e a) :
    TerminalMatrix p q e a (pack p q e a d) := by
  constructor
  · intro i j
    change p^(e i+1) ∣ (p^e i*(d i j).val)*p
    rw [Nat.mul_right_comm,← Nat.pow_succ]
    exact Nat.dvd_mul_right _ _
  · intro i j hj
    have eq : p^(activeDepth q e a j)=1 := by simp [activeDepth,hj]
    have h := Nat.lt_of_lt_of_le (d i j).isLt (Nat.le_of_eq eq)
    change p^e i*(d i j).val=0
    rw [show (d i j).val=0 by omega,Nat.mul_zero]

def unpack (a : Nat) (c : Entries p q e) (hc : TerminalMatrix p q e a c) :
    Digits p q e a := fun i j => ⟨(c i j).val / p^e i, by
  by_cases hj : e j+1<a
  · simp [activeDepth,hj,hc.2 i j hj]
  · rw [activeDepth,ite_eq_right hj,Nat.pow_one,Nat.div_lt_iff_lt_mul (Nat.pow_pos hpos),
      Nat.mul_comm p (p^e i),← Nat.pow_succ]
    exact (c i j).isLt⟩

theorem pack_unpack (a : Nat) (c : Entries p q e) (hc : TerminalMatrix p q e a c) :
    pack p q e a (unpack p q e a c hc) = c := by
  funext i j
  apply Fin.ext
  change p^e i*((c i j).val / p^e i)=(c i j).val
  have h := (power_annihilation_iff p (e i+1) 1 (c i j).val hpos).1
    (by simpa using hc.1 i j)
  have hh : p^e i ∣ (c i j).val := by simpa [threshold] using h
  rw [Nat.mul_comm,Nat.div_mul_cancel hh]

theorem unpack_pack (a : Nat) (d : Digits p q e a) :
    unpack p q e a (pack p q e a d) (pack_terminal p q e a d) = d := by
  funext i j
  apply Fin.ext
  change (p^e i*(d i j).val) / p^e i=(d i j).val
  rw [Nat.mul_comm,Nat.mul_div_cancel _ (Nat.pow_pos hpos)]

theorem map_ext (c d : Observation O O) (eq : c.map=d.map) : c=d := by
  cases c; cases d; cases eq; rfl

def packAnn (a : Nat) (ha : 2 ≤ a) (upper : ∀ j, e j+1 ≤ a) (d : Digits p q e a) :
    {c : Observation O O // Ann p c} :=
  let c := pack p q e a d
  let h := pack_terminal p q e a d
  ⟨matrixObservation p q e hpos c (terminal_matrix_valid p q e a c h),
    terminal_matrix_ann p q e a ha upper c h⟩

theorem entries_packAnn (a : Nat) (ha : 2 ≤ a) (upper : ∀ j, e j+1 ≤ a) (d : Digits p q e a) :
    entriesOf p q e (packAnn p q e a ha upper d).val = pack p q e a d := by
  funext i j
  exact entry_from_unit p q hp e _ i j

def annihilatorCodec (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) :
    FiniteCodec {c : Observation O O // Ann p c} (p^(q*maxSourceCount q e a)) := by
  let codec := digitsCodec p q e a
  let read (c : {c : Observation O O // Ann p c}) :=
    unpack p q e a (entriesOf p q e c.val) ((ann_iff_entries p q e a ha m hm upper c.val).1 c.property)
  let write := packAnn p q e a ha upper
  refine ⟨fun c => codec.encode (read c),fun r => write (codec.decode r),?_,?_⟩
  · intro c
    rw [codec.left]
    apply Subtype.ext
    apply map_ext
    funext x
    have hh := pack_unpack p q e a (entriesOf p q e c.val)
      ((ann_iff_entries p q e a ha m hm upper c.val).1 c.property)
    change matrixAction p q e hpos (pack p q e a (read c)) x = c.val.map x
    exact (congrArg (fun t => matrixAction p q e hpos t x) hh).trans ((entries_exact p q e c.val).2 x)
  · intro r
    have h (d : Digits p q e a) : read (write d) = d := by
      have eq := entries_packAnn p q e a ha upper d
      have hu := unpack_pack p q e a d
      have rr (c₁ c₂ : Entries p q e) (h₁ : TerminalMatrix p q e a c₁)
          (h₂ : TerminalMatrix p q e a c₂) (eq : c₁=c₂) :
          unpack p q e a c₁ h₁ = unpack p q e a c₂ h₂ := by cases eq; rfl
      exact (rr _ _ _ _ eq).trans hu
    rw [h,codec.right]

end Coordinates

#print axioms ann_iff_entries
#print axioms annihilatorCodec
#print axioms trivial_ann
end SignalY.ExactInvisibleAnnihilator
