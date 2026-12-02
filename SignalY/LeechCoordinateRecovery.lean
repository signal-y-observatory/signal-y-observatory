import SignalY.LeechAffineAudit
import SignalY.GolayInheritedBundle
namespace SignalY.Leech
def liftCoordinate (x m : Int) : Int := (x-m)/4
def lowCoordinate (x m : Int) : Int := ((x-m)/2)%2
theorem coordinate_reconstruct (x m : Int) (h : x%2=m) (hm : m=0 ∨ m=1) :
    m + 2*lowCoordinate x m + 4*liftCoordinate x m = x := by
  unfold lowCoordinate liftCoordinate
  omega
theorem coordinate_recover (m d q : Int) (hm : m=0 ∨ m=1) (hd : d=0 ∨ d=1) :
    (m+2*d+4*q)%2=m ∧ lowCoordinate (m+2*d+4*q) m=d ∧
    liftCoordinate (m+2*d+4*q) m=q := by
  unfold lowCoordinate liftCoordinate
  omega
theorem carrier_coordinate_recover (x : Fin 24 → Int) (hx : LeechMember x) :
    ∃ m : Int, (m=0 ∨ m=1) ∧ GolayMember (residueWord x m) ∧
    ∀ i, m+2*lowCoordinate (x i) m+4*liftCoordinate (x i) m=x i := by
  obtain ⟨m,hm,hp,hc,hs⟩ := hx
  exact ⟨m,hm,hc,fun i => coordinate_reconstruct (x i) m (hp i) hm⟩
#print axioms coordinate_reconstruct
#print axioms coordinate_recover
#print axioms carrier_coordinate_recover
end SignalY.Leech
namespace SignalY.Leech
theorem observation_coordinate_recovery (b : Fin 24 → Int)
    (anchors : List (Fin 24 → Int)) (hb : LeechMember b)
    (ha : ∀ a ∈ anchors, LeechMember a) :
    (∃ m : Int, (m=0 ∨ m=1) ∧
      GolayMember (residueWord (observationPath b anchors) m) ∧
      ∀ i, m+2*lowCoordinate (observationPath b anchors i) m+
        4*liftCoordinate (observationPath b anchors i) m=observationPath b anchors i) ∧
    observationPath (observationPath b anchors) anchors.reverse = b :=
  ⟨carrier_coordinate_recover _ (inherited_path b anchors hb ha),
    observation_path_reverse b anchors⟩
#print axioms observation_coordinate_recovery
end SignalY.Leech
namespace SignalY.Leech
-- Inherit the coordinate decomposition and solve the remaining sum constraint.
theorem lift_sum_constraint (m w free last : Int)
    (h : (24*m+2*w+4*(free+last))%8=4*m)
    (hm : m=0 ∨ m=1) :
    (20*m+2*w)%4=0 ∧
    last%2=(-(20*m+2*w)/4-free)%2 := by
  rcases hm with rfl|rfl <;> omega
theorem lift_parameter_recover (last offset : Int)
    (ho : offset=0 ∨ offset=1) (h : last%2=offset) :
    offset+2*((last-offset)/2)=last := by omega
theorem lift_parameter_synth (offset z : Int)
    (ho : offset=0 ∨ offset=1) :
    (offset+2*z)%2=offset ∧ (offset+2*z-offset)/2=z := by omega
#print axioms lift_sum_constraint
#print axioms lift_parameter_recover
#print axioms lift_parameter_synth
end SignalY.Leech
namespace SignalY.Leech
theorem lift_sum_reconstruct (m w free last : Int)
    (hm : m=0 ∨ m=1) (hbase : (20*m+2*w)%4=0)
    (h : last%2=(-(20*m+2*w)/4-free)%2) :
    (24*m+2*w+4*(free+last))%8=4*m := by
  rcases hm with rfl|rfl <;> omega
theorem lift_constraint_iff (m w free last : Int) (hm : m=0 ∨ m=1) :
    (24*m+2*w+4*(free+last))%8=4*m ↔
    (20*m+2*w)%4=0 ∧ last%2=(-(20*m+2*w)/4-free)%2 :=
  ⟨fun h => lift_sum_constraint m w free last h hm,
    fun h => lift_sum_reconstruct m w free last hm h.1 h.2⟩
#print axioms lift_constraint_iff
end SignalY.Leech
namespace SignalY.Leech
theorem coordinate_sum_fold (x : Fin 24 → Int) (m : Int)
    (hm : m=0 ∨ m=1) (hp : ∀ i, x i%2=m) (l : List Nat) (u : Int) :
    l.foldl (fun a i => a+x ⟨i%24, Nat.mod_lt _ (by decide)⟩) u =
    u + l.foldl (fun a i => a+(m+2*lowCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m+
      4*liftCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m)) 0 := by
  have eq : (fun (a : Int) (i : Nat) => a+x ⟨i%24, Nat.mod_lt _ (by decide)⟩) =
      (fun a i => a+(m+2*lowCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m+
      4*liftCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m)) := by
    funext a i
    rw [coordinate_reconstruct _ m (hp _) hm]
  rw [← eq]
  have shift : ∀ (xs : List Nat) (a b : Int),
      xs.foldl (fun a i => a+x ⟨i%24, Nat.mod_lt _ (by decide)⟩) (a+b) =
      a+xs.foldl (fun a i => a+x ⟨i%24, Nat.mod_lt _ (by decide)⟩) b := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons i rest ih =>
      intro a b
      simp only [List.foldl_cons]
      rw [show a+b+x ⟨i%24, Nat.mod_lt _ (by decide)⟩ =
        a+(b+x ⟨i%24, Nat.mod_lt _ (by decide)⟩) by omega]
      exact ih _ _
  simpa using shift l u 0

#print axioms coordinate_sum_fold
end SignalY.Leech
namespace SignalY.Leech
theorem decomposed_sum (x : Fin 24 → Int) (m : Int)
    (hm : m=0 ∨ m=1) (hp : ∀ i, x i%2=m) (l : List Nat) (u v w : Int) :
    l.foldl (fun a i => a+x ⟨i%24, Nat.mod_lt _ (by decide)⟩) (u+2*v+4*w) =
    u+(l.length : Int)*m+
      2*l.foldl (fun a i => a+lowCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m) v+
      4*l.foldl (fun a i => a+liftCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m) w := by
  induction l generalizing u v w with
  | nil => simp
  | cons i rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h := coordinate_reconstruct (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m (hp _) hm
    rw [show u+2*v+4*w+x ⟨i%24, Nat.mod_lt _ (by decide)⟩ =
      (u+m)+2*(v+lowCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m)+
      4*(w+liftCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m) by omega]
    rw [ih]
    simp [Int.add_mul]
    omega
#print axioms decomposed_sum
end SignalY.Leech
namespace SignalY.Leech
def lowSum (x : Fin 24 → Int) (m : Int) : Int :=
  (List.range 24).foldl (fun a i => a+lowCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m) 0
def freeSum (x : Fin 24 → Int) (m : Int) : Int :=
  (List.range 23).foldl (fun a i => a+liftCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m) 0
theorem carrier_lift_constraint (x : Fin 24 → Int) (hx : LeechMember x) :
    ∃ m : Int, (m=0 ∨ m=1) ∧ GolayMember (residueWord x m) ∧
      (20*m+2*lowSum x m)%4=0 ∧
      (liftCoordinate (x ⟨23,by decide⟩) m)%2=
        (-(20*m+2*lowSum x m)/4-freeSum x m)%2 := by
  obtain ⟨m,hm,hp,hg,hs⟩ := hx
  have h := decomposed_sum x m hm hp (List.range 24) 0 0 0
  change coordinateSum x % 8 = 4*m at hs
  have e : coordinateSum x = 24*m+2*lowSum x m+
      4*(freeSum x m+liftCoordinate (x ⟨23,by decide⟩) m) := by
    have split : List.range 24 = List.range 23 ++ [23] := by decide
    have hl : (List.range 24).foldl (fun a i => a+liftCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m) 0 =
        freeSum x m+liftCoordinate (x ⟨23,by decide⟩) m := by
      rw [split, List.foldl_append]
      rfl
    change coordinateSum x = _
    have hh : coordinateSum x = 24*m+2*lowSum x m+
        4*((List.range 24).foldl (fun a i => a+liftCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m) 0) := by
      have cast24 : ((24 : Nat) : Int) = 24 := by decide
      simpa only [Int.mul_zero, Int.add_zero, List.length_range, Int.zero_add, coordinateSum, lowSum, cast24] using h
    rw [hh, hl]

  rw [e] at hs
  exact ⟨m,hm,hg,lift_sum_constraint m _ _ _ hs hm⟩
#print axioms carrier_lift_constraint
end SignalY.Leech
namespace SignalY.Leech
theorem carrier_final_lift_recovery (x : Fin 24 → Int) (hx : LeechMember x) :
    ∃ m : Int, (m=0 ∨ m=1) ∧ GolayMember (residueWord x m) ∧
      ∃ offset : Int, offset = (-(20*m+2*lowSum x m)/4-freeSum x m)%2 ∧
        offset+2*((liftCoordinate (x ⟨23,by decide⟩) m-offset)/2) =
          liftCoordinate (x ⟨23,by decide⟩) m := by
  obtain ⟨m,hm,hg,_,hl⟩ := carrier_lift_constraint x hx
  let offset := (-(20*m+2*lowSum x m)/4-freeSum x m)%2
  have ho : offset=0 ∨ offset=1 := by dsimp [offset]; omega
  exact ⟨m,hm,hg,offset,rfl,lift_parameter_recover _ offset ho hl⟩
#print axioms carrier_final_lift_recovery
end SignalY.Leech
namespace SignalY.Leech
theorem carrier_reconstruction (x : Fin 24 → Int) (hx : LeechMember x) :
    ∃ m : Int, (m=0 ∨ m=1) ∧
      encode24 (recoverMessage (residueWord x m)) = residueWord x m ∧
      (∀ i, m+2*lowCoordinate (x i) m+4*liftCoordinate (x i) m=x i) ∧
      (let o := (-(20*m+2*lowSum x m)/4-freeSum x m)%2
       o+2*((liftCoordinate (x ⟨23,by decide⟩) m-o)/2)=
         liftCoordinate (x ⟨23,by decide⟩) m) := by
  obtain ⟨m,hm,hpar,hg,hs⟩ := hx
  have h := decomposed_sum x m hm hpar (List.range 24) 0 0 0
  have split : List.range 24 = List.range 23 ++ [23] := by decide
  have hl : (List.range 24).foldl (fun a i => a+liftCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m) 0 =
      freeSum x m+liftCoordinate (x ⟨23,by decide⟩) m := by
    rw [split, List.foldl_append]
    rfl
  have cast24 : ((24 : Nat) : Int) = 24 := by decide
  have hh : coordinateSum x = 24*m+2*lowSum x m+
      4*((List.range 24).foldl (fun a i => a+liftCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m) 0) := by
    simpa only [Int.mul_zero, Int.add_zero, List.length_range, Int.zero_add, coordinateSum, lowSum, cast24] using h
  change coordinateSum x % 8 = 4*m at hs
  rw [hh,hl] at hs
  have hc := (lift_sum_constraint m _ _ _ hs hm).2
  refine ⟨m,hm,codeword_roundtrip _ hg,fun i => coordinate_reconstruct _ _ (hpar i) hm,?_⟩
  apply lift_parameter_recover
  · omega
  · exact hc
#print axioms carrier_reconstruction
end SignalY.Leech
namespace SignalY.Leech
theorem carrier_synthesis (m : Int) (d q : Fin 24 → Int)
    (hm : m=0 ∨ m=1) (hd : ∀ i, d i=0 ∨ d i=1)
    (hg : GolayMember (residueWord (fun i => m+2*d i+4*q i) m))
    (hs : coordinateSum (fun i => m+2*d i+4*q i)%8=4*m) :
    LeechMember (fun i => m+2*d i+4*q i) ∧
      (∀ i, lowCoordinate (m+2*d i+4*q i) m=d i ∧
        liftCoordinate (m+2*d i+4*q i) m=q i) := by
  exact ⟨⟨m,hm,fun i => (coordinate_recover m (d i) (q i) hm (hd i)).1,hg,hs⟩,
    fun i => (coordinate_recover m (d i) (q i) hm (hd i)).2⟩
#print axioms carrier_synthesis
end SignalY.Leech
namespace SignalY.Leech
theorem parameter_sum_synthesis (m w free z : Int)
    (hm : m=0 ∨ m=1) (hb : (20*m+2*w)%4=0) :
    let o := (-(20*m+2*w)/4-free)%2
    (24*m+2*w+4*(free+(o+2*z)))%8=4*m ∧
      (o+2*z-o)/2=z := by
  dsimp
  let o := (-(20*m+2*w)/4-free)%2
  have ho : o=0 ∨ o=1 := by dsimp [o]; omega
  have h := lift_parameter_synth o z ho
  exact ⟨lift_sum_reconstruct m w free (o+2*z) hm hb h.1,h.2⟩
#print axioms parameter_sum_synthesis
end SignalY.Leech
namespace SignalY.Leech
theorem golay_parameter_base (c : Nat) (hc : GolayMember c) (m : Int)
    (hm : m=0 ∨ m=1) : (20*m+2*(weight c : Int))%4=0 := by
  obtain ⟨a,ha,rfl⟩ := hc
  have hmem : encode24 a ∈ codewords := by
    apply List.mem_map.mpr
    exact ⟨a,List.mem_range.mpr ha,rfl⟩
  have h := List.all_eq_true.mp golay_weights _ hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

#print axioms golay_parameter_base
end SignalY.Leech
namespace SignalY.Leech
theorem synthesis_residue_bit (m : Int) (d q : Fin 24 → Int)
    (hd : ∀ i, d i=0 ∨ d i=1) (i : Nat) :
    (residueWord (fun j => m+2*d j+4*q j) m).testBit i =
      decide (i<24 ∧ d ⟨i%24, Nat.mod_lt _ (by decide)⟩=1) := by
  rw [residueWord_test]
  have h := hd ⟨i%24, Nat.mod_lt _ (by decide)⟩
  unfold residueBit
  have e : (m+2*d ⟨i%24, Nat.mod_lt _ (by decide)⟩+
      4*q ⟨i%24, Nat.mod_lt _ (by decide)⟩-m)%4=2 ↔
      d ⟨i%24, Nat.mod_lt _ (by decide)⟩=1 := by omega
  simp [e]
#print axioms synthesis_residue_bit
end SignalY.Leech
namespace SignalY.Leech
theorem synthesis_residue_word (m : Int) (d q : Fin 24 → Int) (c : Nat)
    (hd : ∀ i, d i=0 ∨ d i=1)
    (hc : ∀ i : Nat, c.testBit i = decide (i<24 ∧ d ⟨i%24, Nat.mod_lt _ (by decide)⟩=1)) :
    residueWord (fun j => m+2*d j+4*q j) m = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [synthesis_residue_bit m d q hd i, hc i]
#print axioms synthesis_residue_word
end SignalY.Leech
namespace SignalY.Leech
theorem synthesis_from_residue (x : Fin 24 → Int) (m : Int)
    (hm : m=0 ∨ m=1) (hp : ∀ i, x i%2=m)
    (q : Fin 24 → Int) :
    residueWord (fun i => m+2*lowCoordinate (x i) m+4*q i) m = residueWord x m := by
  have hd : ∀ i, lowCoordinate (x i) m=0 ∨ lowCoordinate (x i) m=1 := by
    intro i
    unfold lowCoordinate
    omega
  apply synthesis_residue_word m _ q _ hd
  intro i
  rw [residueWord_test]
  have h := coordinate_reconstruct (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m (hp _) hm
  unfold residueBit
  have e : (x ⟨i%24, Nat.mod_lt _ (by decide)⟩-m)%4=2 ↔
      lowCoordinate (x ⟨i%24, Nat.mod_lt _ (by decide)⟩) m=1 := by
    have hb := hd ⟨i%24, Nat.mod_lt _ (by decide)⟩
    omega
  simp [e]
#print axioms synthesis_from_residue
end SignalY.Leech
namespace SignalY.Leech
theorem inherited_lift_synthesis (x : Fin 24 → Int) (m : Int)
    (hm : m=0 ∨ m=1) (hp : ∀ i, x i%2=m)
    (hg : GolayMember (residueWord x m)) (q : Fin 24 → Int)
    (hs : coordinateSum (fun i => m+2*lowCoordinate (x i) m+4*q i)%8=4*m) :
    LeechMember (fun i => m+2*lowCoordinate (x i) m+4*q i) ∧
    residueWord (fun i => m+2*lowCoordinate (x i) m+4*q i) m = residueWord x m ∧
    (∀ i, liftCoordinate (m+2*lowCoordinate (x i) m+4*q i) m=q i) := by
  have hr := synthesis_from_residue x m hm hp q
  have hd : ∀ i, lowCoordinate (x i) m=0 ∨ lowCoordinate (x i) m=1 := by
    intro i
    unfold lowCoordinate
    omega
  have h := carrier_synthesis m (fun i => lowCoordinate (x i) m) q hm hd (hr.symm ▸ hg) hs
  exact ⟨h.1,hr,fun i => (h.2 i).2⟩
#print axioms inherited_lift_synthesis
end SignalY.Leech
namespace SignalY.Leech
theorem inherited_even_lift_movement (x : Fin 24 → Int) (hx : LeechMember x)
    (z : Fin 24 → Int) : LeechMember (fun i => x i+8*z i) := by
  obtain ⟨m,hm,hp,hg,hs⟩ := hx
  have hr := synthesis_from_residue x m hm hp (fun i => liftCoordinate (x i) m+2*z i)
  have eq : (fun i => m+2*lowCoordinate (x i) m+4*(liftCoordinate (x i) m+2*z i)) =
      (fun i => x i+8*z i) := by
    funext i
    have h := coordinate_reconstruct (x i) m (hp i) hm
    omega
  rw [eq] at hr
  refine ⟨m,hm,?_,hr.symm ▸ hg,?_⟩
  · intro i
    change (x i+8*z i)%2=m
    have h := hp i
    omega
  · have hsum : ∀ (l : List Nat) (a b : Int), a%8=b%8 →
      (l.foldl (fun a i => a+(x ⟨i%24, Nat.mod_lt _ (by decide)⟩+8*z ⟨i%24, Nat.mod_lt _ (by decide)⟩)) a)%8 =
      (l.foldl (fun a i => a+x ⟨i%24, Nat.mod_lt _ (by decide)⟩) b)%8 := by
      intro l
      induction l with
      | nil => intro a b h; exact h
      | cons i rest ih =>
        intro a b h
        simp only [List.foldl_cons]
        apply ih
        omega
    exact (hsum (List.range 24) 0 0 rfl).trans hs

#print axioms inherited_even_lift_movement
end SignalY.Leech
