import SignalY.LeechIndex
namespace SignalY.Leech
theorem bounded_coordinate_synthesis (m d q : Int)
    (hm : m=0 ∨ m=1) (hd : d=0 ∨ d=1) (hq : 0 ≤ q ∧ q < 2) :
    (0 ≤ m+2*d+4*q ∧ m+2*d+4*q < 8) ∧
    (m+2*d+4*q)%2=m ∧
    lowCoordinate (m+2*d+4*q) m=d ∧
    liftCoordinate (m+2*d+4*q) m=q := by
  exact ⟨by omega, coordinate_recover m d q hm hd⟩

theorem bounded_parameter_synthesis (m : Int) (d q : Fin 24 → Int)
    (hm : m=0 ∨ m=1) (hd : ∀ i, d i=0 ∨ d i=1)
    (hq : ∀ i, 0 ≤ q i ∧ q i<2)
    (hg : GolayMember (residueWord (fun i => m+2*d i+4*q i) m))
    (hs : coordinateSum (fun i => m+2*d i+4*q i)%8=4*m) :
    ∃ x : Fin 24 → Int, LeechMember x ∧
      (∀ i, 0 ≤ x i ∧ x i<8) ∧
      (∀ i, x i%2=m ∧ lowCoordinate (x i) m=d i ∧ liftCoordinate (x i) m=q i) := by
  refine ⟨fun i => m+2*d i+4*q i, (carrier_synthesis m d q hm hd hg hs).1, ?_, ?_⟩
  · intro i
    exact (bounded_coordinate_synthesis m (d i) (q i) hm (hd i) (hq i)).1
  · intro i
    exact (bounded_coordinate_synthesis m (d i) (q i) hm (hd i) (hq i)).2
#print axioms bounded_coordinate_synthesis
#print axioms bounded_parameter_synthesis
end SignalY.Leech

namespace SignalY.Leech
theorem parameter_fold_synthesis (m : Int) (d q : Fin 24 → Int)
    (l : List Nat) (u v w : Int) :
    l.foldl (fun z i => z+(m+2*d ⟨i%24,Nat.mod_lt _ (by decide)⟩+
      4*q ⟨i%24,Nat.mod_lt _ (by decide)⟩)) (u+2*v+4*w) =
      u+(l.length:Int)*m+
      2*l.foldl (fun z i => z+d ⟨i%24,Nat.mod_lt _ (by decide)⟩) v+
      4*l.foldl (fun z i => z+q ⟨i%24,Nat.mod_lt _ (by decide)⟩) w := by
  induction l generalizing u v w with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons,List.length_cons]
    rw [show u+2*v+4*w+(m+2*d ⟨i%24,Nat.mod_lt _ (by decide)⟩+
      4*q ⟨i%24,Nat.mod_lt _ (by decide)⟩) =
      (u+m)+2*(v+d ⟨i%24,Nat.mod_lt _ (by decide)⟩)+
      4*(w+q ⟨i%24,Nat.mod_lt _ (by decide)⟩) by omega]
    rw [ih]
    simp [Int.add_mul]
    omega

theorem parameter_sum_identity (m : Int) (d q : Fin 24 → Int) :
    coordinateSum (fun i => m+2*d i+4*q i) =
      24*m+2*(List.range 24).foldl (fun z i => z+d ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0+
      4*(List.range 24).foldl (fun z i => z+q ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0 := by
  have cast24 : ((24 : Nat) : Int) = 24 := by decide
  simpa only [coordinateSum,Int.mul_zero,Int.add_zero,Int.zero_add,List.length_range,cast24] using
    parameter_fold_synthesis m d q (List.range 24) 0 0 0
#print axioms parameter_fold_synthesis
#print axioms parameter_sum_identity
end SignalY.Leech

namespace SignalY.Leech
def completeLift (free : Fin 23 → Int) (last : Int) (i : Fin 24) : Int :=
  if h : i.val < 23 then free ⟨i.val,h⟩ else last

theorem completeLift_sum (free : Fin 23 → Int) (last : Int) :
    (List.range 24).foldl (fun z i => z+completeLift free last ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0 =
    (List.range 23).foldl (fun z i => z+completeLift free last ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0+last := by
  rw [show List.range 24 = List.range 23 ++ [23] by decide,List.foldl_append]
  rfl

theorem completeLift_free_sum (free : Fin 23 → Int) (a b : Int) :
    (List.range 23).foldl (fun z i => z+completeLift free a ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0 =
    (List.range 23).foldl (fun z i => z+completeLift free b ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0 := by
  have aux : ∀ (l : List Nat) (z : Int), (∀ i ∈ l, i<23) →
      l.foldl (fun z i => z+completeLift free a ⟨i%24,Nat.mod_lt _ (by decide)⟩) z =
      l.foldl (fun z i => z+completeLift free b ⟨i%24,Nat.mod_lt _ (by decide)⟩) z := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons i l ih =>
      intro z h
      have hi : i<23 := h i (by simp)
      have hm : i%24<23 := by omega
      simp only [List.foldl_cons,completeLift,hm, dite_true]
      apply ih
      intro j hj
      exact h j (by simp [hj])
  exact aux _ _ (fun i hi => List.mem_range.mp hi)

theorem completeLift_constraint (m w : Int) (free : Fin 23 → Int)
    (hm : m=0 ∨ m=1) (hw : w%2=0) :
    ∃ last : Int, (0≤last ∧ last<2) ∧
      (24*m+2*w+4*(List.range 24).foldl
        (fun z i => z+completeLift free last ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0)%8=4*m := by
  let s := (List.range 23).foldl (fun z i => z+completeLift free 0 ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0
  obtain ⟨last,hb,hs⟩ := residue_last_bit_exists m w s hm hw
  refine ⟨last,hb,?_⟩
  rw [completeLift_sum,completeLift_free_sum free last 0]
  exact hs
#print axioms completeLift_constraint
end SignalY.Leech

namespace SignalY.Leech
theorem independent_lift_synthesis (m : Int) (d : Fin 24 → Int)
    (free : Fin 23 → Int) (c : Nat)
    (hm : m=0 ∨ m=1) (hd : ∀ i, d i=0 ∨ d i=1)
    (hf : ∀ i, 0≤free i ∧ free i<2)
    (hc : GolayMember c)
    (hb : ∀ i : Nat, c.testBit i = decide (i<24 ∧ d ⟨i%24,Nat.mod_lt _ (by decide)⟩=1))
    (hw : ((List.range 24).foldl (fun z i => z+d ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0)%2=0) :
    ∃ x : Fin 24 → Int, LeechMember x ∧
      (∀ i, 0≤x i ∧ x i<8) ∧
      (∀ i, x i%2=m ∧ lowCoordinate (x i) m=d i) ∧
      residueWord x m=c ∧
      (∀ i : Fin 23, liftCoordinate (x ⟨i.val,by omega⟩) m=free i) := by
  obtain ⟨last,hl,hs⟩ := completeLift_constraint m _ free hm hw
  let q := completeLift free last
  have hq : ∀ i, 0≤q i ∧ q i<2 := by
    intro i
    unfold q completeLift
    split
    · exact hf _
    · exact hl
  let x : Fin 24 → Int := fun i => m+2*d i+4*q i
  have hr : residueWord x m=c := synthesis_residue_word m d q c hd hb
  have hsum : coordinateSum x %8=4*m := by
    change coordinateSum (fun i => m+2*d i+4*q i)%8=4*m
    rw [parameter_sum_identity]
    exact hs
  have hmem := carrier_synthesis m d q hm hd (hr.symm ▸ hc) hsum
  refine ⟨x,hmem.1,?_,?_,hr,?_⟩
  · intro i
    exact (bounded_coordinate_synthesis m (d i) (q i) hm (hd i) (hq i)).1
  · intro i
    exact ⟨(coordinate_recover m (d i) (q i) hm (hd i)).1,(hmem.2 i).1⟩
  · intro i
    have e := (hmem.2 (⟨i.val,by omega⟩ : Fin 24)).2
    exact e.trans (by simp [q,completeLift,i.isLt])
#print axioms independent_lift_synthesis
end SignalY.Leech

namespace SignalY.Leech
def codeCoordinate (c : Nat) (i : Fin 24) : Int :=
  if c.testBit i.val then 1 else 0

theorem codeCoordinate_binary (c : Nat) (i : Fin 24) :
    codeCoordinate c i=0 ∨ codeCoordinate c i=1 := by
  unfold codeCoordinate
  split <;> simp

theorem codeCoordinate_weight (c : Nat) :
    (List.range 24).foldl (fun z i => z+codeCoordinate c ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0 = (weight c : Int) := by
  have aux : ∀ (l : List Nat) (z : Nat), (∀ i ∈ l, i<24) →
      l.foldl (fun z i => z+codeCoordinate c ⟨i%24,Nat.mod_lt _ (by decide)⟩) (z:Int) =
      ((l.foldl (fun z i => z+if c.testBit i then 1 else 0) z : Nat):Int) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons i l ih =>
      intro z h
      have hi := h i (by simp)
      simp only [List.foldl_cons,codeCoordinate,Nat.mod_eq_of_lt hi]
      cases e : c.testBit i <;> simp [e] <;>
        exact ih _ (fun j hj => h j (by simp [hj]))
  exact aux _ 0 (fun i hi => List.mem_range.mp hi)

theorem codeCoordinate_even (c : Nat) (hc : GolayMember c) :
    ((List.range 24).foldl (fun z i => z+codeCoordinate c ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0)%2=0 := by
  rw [codeCoordinate_weight]
  have h := golay_parameter_base c hc 0 (Or.inl rfl)
  omega
#print axioms codeCoordinate_weight
#print axioms codeCoordinate_even
end SignalY.Leech

namespace SignalY.Leech
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem golay_width_certificate : messages.all (fun m => encode24 m < 2^24) = true := by
  apply List.all_eq_true.mpr
  intro m _
  exact decide_eq_true (KernelMovement.encode24_width m)

#print axioms golay_width_certificate

theorem golay_word_width (c : Nat) (hc : GolayMember c) : c < 2^24 := by
  obtain ⟨m,hm,rfl⟩ := hc
  exact of_decide_eq_true (List.all_eq_true.mp golay_width_certificate m (by simpa [messages] using hm))

theorem codeCoordinate_bits (c : Nat) (hc : GolayMember c) (i : Nat) :
    c.testBit i = decide (i<24 ∧ codeCoordinate c ⟨i%24,Nat.mod_lt _ (by decide)⟩=1) := by
  by_cases hi : i<24
  · simp [hi,codeCoordinate,Nat.mod_eq_of_lt hi]
  · have h : c < 2^i := Nat.lt_of_lt_of_le (golay_word_width c hc) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h]
    simp [hi]

theorem golay_free_synthesis (m : Int) (c : Nat) (free : Fin 23 → Int)
    (hm : m=0 ∨ m=1) (hc : GolayMember c) (hf : ∀ i, 0≤free i ∧ free i<2) :
    ∃ x : Fin 24 → Int, LeechMember x ∧
      (∀ i, 0≤x i ∧ x i<8) ∧
      (∀ i, x i%2=m ∧ lowCoordinate (x i) m=codeCoordinate c i) ∧
      residueWord x m=c ∧
      (∀ i : Fin 23, liftCoordinate (x ⟨i.val,by omega⟩) m=free i) :=
  independent_lift_synthesis m (codeCoordinate c) free c hm
    (codeCoordinate_binary c) hf hc (codeCoordinate_bits c hc) (codeCoordinate_even c hc)
#print axioms golay_free_synthesis
end SignalY.Leech

namespace SignalY.Leech
theorem golay_free_unique (x y : Fin 24 → Int) (m : Int) (c : Nat)
    (free : Fin 23 → Int) (hm : m=0 ∨ m=1)
    (hx : LeechMember x) (hy : LeechMember y)
    (bx : ∀ i, 0≤x i ∧ x i<8) (byy : ∀ i, 0≤y i ∧ y i<8)
    (px : ∀ i, x i%2=m ∧ lowCoordinate (x i) m=codeCoordinate c i)
    (py : ∀ i, y i%2=m ∧ lowCoordinate (y i) m=codeCoordinate c i)
    (fx : ∀ i : Fin 23, liftCoordinate (x ⟨i.val,by omega⟩) m=free i)
    (fy : ∀ i : Fin 23, liftCoordinate (y ⟨i.val,by omega⟩) m=free i) :
    x=y := by
  have freeeq : ∀ i : Fin 23, x ⟨i.val,by omega⟩=y ⟨i.val,by omega⟩ := by
    intro i
    have a := coordinate_reconstruct _ m (px ⟨i.val,by omega⟩).1 hm
    have b := coordinate_reconstruct _ m (py ⟨i.val,by omega⟩).1 hm
    rw [(px ⟨i.val,by omega⟩).2,fx i] at a
    rw [(py ⟨i.val,by omega⟩).2,fy i] at b
    exact a.symm.trans b
  have sums : ∀ (l : List Nat) (z : Int), (∀ i ∈ l, i<23) →
      l.foldl (fun a i => a+x ⟨i%24,Nat.mod_lt _ (by decide)⟩) z =
      l.foldl (fun a i => a+y ⟨i%24,Nat.mod_lt _ (by decide)⟩) z := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons i l ih =>
      intro z h
      have hi := h i (by simp)
      simp only [List.foldl_cons,Nat.mod_eq_of_lt (show i<24 by omega)]
      rw [freeeq ⟨i,hi⟩]
      exact ih _ (fun j hj => h j (by simp [hj]))
  obtain ⟨mx,_,hxpar,_,sx⟩ := hx
  obtain ⟨my,_,hypar,_,sy⟩ := hy
  have ex : mx=m := (hxpar 0).symm.trans (px 0).1
  have ey : my=m := (hypar 0).symm.trans (py 0).1
  subst mx
  subst my
  have e := sums (List.range 23) 0 (fun i hi => List.mem_range.mp hi)
  change coordinateSum x %8=4*m at sx
  change coordinateSum y %8=4*m at sy
  unfold coordinateSum at sx sy
  rw [show List.range 24=List.range 23++[23] by decide,List.foldl_append] at sx sy
  simp only [List.foldl_cons,List.foldl_nil] at sx sy
  rw [e] at sx
  have last : x ⟨23,by decide⟩=y ⟨23,by decide⟩ := by
    have a := bx ⟨23,by decide⟩
    have b := byy ⟨23,by decide⟩
    change ((List.range 23).foldl (fun a i => a+y ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0 + x ⟨23,by decide⟩)%8=4*m at sx
    change ((List.range 23).foldl (fun a i => a+y ⟨i%24,Nat.mod_lt _ (by decide)⟩) 0 + y ⟨23,by decide⟩)%8=4*m at sy
    omega
  funext i
  by_cases hi : i.val<23
  · exact freeeq ⟨i.val,hi⟩
  · have hib := i.isLt
    have he : i=⟨23,by decide⟩ := Fin.ext (by change i.val = 23; omega)
    rw [he]
    exact last
#print axioms golay_free_unique

theorem golay_free_exact (m : Int) (c : Nat) (free : Fin 23 → Int)
    (hm : m=0 ∨ m=1) (hc : GolayMember c) (hf : ∀ i, 0≤free i ∧ free i<2) :
    ∃ x : Fin 24 → Int, (LeechMember x ∧
      (∀ i, 0≤x i ∧ x i<8) ∧
      (∀ i, x i%2=m ∧ lowCoordinate (x i) m=codeCoordinate c i) ∧
      residueWord x m=c ∧
      (∀ i : Fin 23, liftCoordinate (x ⟨i.val,by omega⟩) m=free i)) ∧
      (∀ y : Fin 24 → Int, (LeechMember y ∧
      (∀ i, 0≤y i ∧ y i<8) ∧
      (∀ i, y i%2=m ∧ lowCoordinate (y i) m=codeCoordinate c i) ∧
      residueWord y m=c ∧
      (∀ i : Fin 23, liftCoordinate (y ⟨i.val,by omega⟩) m=free i)) → y=x) := by
  obtain ⟨x,hx,bx,px,rx,fx⟩ := golay_free_synthesis m c free hm hc hf
  refine ⟨x,⟨hx,bx,px,rx,fx⟩,?_⟩
  intro y hy
  obtain ⟨hy,byy,py,ry,fy⟩ := hy
  exact golay_free_unique y x m c free hm hy hx byy bx py px fy fx
#print axioms golay_free_exact

theorem bounded_parameter_recovery (x : Fin 24 → Int) (hx : LeechMember x)
    (bx : ∀ i, 0≤x i ∧ x i<8) :
    ∃ m : Int, ∃ c : Nat, ∃ free : Fin 23 → Int,
      (m=0 ∨ m=1) ∧ GolayMember c ∧ (∀ i, 0≤free i ∧ free i<2) ∧
      (∀ i, x i%2=m ∧ lowCoordinate (x i) m=codeCoordinate c i) ∧
      residueWord x m=c ∧ (∀ i : Fin 23, liftCoordinate (x ⟨i.val,by omega⟩) m=free i) := by
  obtain ⟨m,hm,hp,hc,hs⟩ := hx
  refine ⟨m,residueWord x m,fun i => liftCoordinate (x ⟨i.val,by omega⟩) m,hm,hc,?_,?_,rfl,fun i => rfl⟩
  · intro i
    have h := bx ⟨i.val,by omega⟩
    have par := hp ⟨i.val,by omega⟩
    change 0 ≤ (x ⟨i.val,by omega⟩-m)/4 ∧ (x ⟨i.val,by omega⟩-m)/4 < 2
    omega
  · intro i
    refine ⟨hp i,?_⟩
    have hi := i.isLt
    unfold codeCoordinate
    rw [residueWord_test]
    simp [hi]
    unfold residueBit
    have ei : (⟨i.val%24,Nat.mod_lt _ (by decide)⟩ : Fin 24)=i := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [ei]
    have par := hp i
    unfold lowCoordinate
    by_cases h : (x i-m)%4=2
    · simp [h]; omega
    · simp [h]; omega
#print axioms bounded_parameter_recovery
end SignalY.Leech

namespace SignalY.Leech
theorem message_free_exact (m : Int) (u : Fin 4096) (free : Fin 23 → Fin 2)
    (hm : m=0 ∨ m=1) :
    ∃ x : Fin 24 → Int, (LeechMember x ∧
      (∀ i, 0≤x i ∧ x i<8) ∧
      (∀ i, x i%2=m ∧ lowCoordinate (x i) m=codeCoordinate (encode24 u.val) i) ∧
      residueWord x m=encode24 u.val ∧
      recoverMessage (residueWord x m)=u.val ∧
      (∀ i : Fin 23, liftCoordinate (x ⟨i.val,by omega⟩) m=(free i).val)) ∧
      (∀ y : Fin 24 → Int, LeechMember y → (∀ i, 0≤y i ∧ y i<8) →
        (∀ i, y i%2=m ∧ lowCoordinate (y i) m=codeCoordinate (encode24 u.val) i) →
        (∀ i : Fin 23, liftCoordinate (y ⟨i.val,by omega⟩) m=(free i).val) → y=x) := by
  have hc : GolayMember (encode24 u.val) := ⟨u.val,u.isLt,rfl⟩
  have hf : ∀ i : Fin 23, 0≤((free i).val:Int) ∧ ((free i).val:Int)<2 := by
    intro i
    have h := (free i).isLt
    omega
  obtain ⟨x,hx,bx,px,rx,fx⟩ := golay_free_synthesis m _ (fun i => (free i).val) hm hc hf
  refine ⟨x,⟨hx,bx,px,rx,?_,fx⟩,?_⟩
  · rw [rx,message_roundtrip u.val u.isLt]
  · intro y hy byy py fy
    exact golay_free_unique y x m _ _ hm hy hx byy bx py px fy fx
#print axioms message_free_exact
end SignalY.Leech

namespace SignalY.Leech
theorem finite_message_recovery (x : Fin 24 → Int) (hx : LeechMember x)
    (bx : ∀ i, 0≤x i ∧ x i<8) :
    ∃ m : Fin 2, ∃ u : Fin 4096, ∃ free : Fin 23 → Fin 2,
      (∀ i, x i%2=(m.val:Int) ∧ lowCoordinate (x i) m.val=codeCoordinate (encode24 u.val) i) ∧
      residueWord x m.val=encode24 u.val ∧
      recoverMessage (residueWord x m.val)=u.val ∧
      (∀ i : Fin 23, liftCoordinate (x ⟨i.val,by omega⟩) m.val=(free i).val) := by
  obtain ⟨m,c,f,hm,hc,hf,hp,hr,hl⟩ := bounded_parameter_recovery x hx bx
  obtain ⟨u,hu,he⟩ := hc
  let p : Fin 2 := ⟨m.toNat,by omega⟩
  let free : Fin 23 → Fin 2 := fun i => ⟨(f i).toNat,by have h := hf i; omega⟩
  have ep : (p.val:Int)=m := by dsimp [p]; omega
  refine ⟨p,⟨u,hu⟩,free,?_,?_,?_,?_⟩
  · intro i
    change x i%2=(p.val:Int) ∧ lowCoordinate (x i) p.val=codeCoordinate (encode24 u) i
    rw [ep,he]
    exact hp i
  · change residueWord x p.val=encode24 u
    rw [ep,he]
    exact hr
  · change recoverMessage (residueWord x p.val)=u
    rw [ep,hr,←he,message_roundtrip u hu]
  · intro i
    rw [ep,hl i]
    have h := hf i
    change f i=((f i).toNat:Int)
    omega
#print axioms finite_message_recovery
end SignalY.Leech

namespace SignalY.Leech
abbrev BoundedLeech := {x : Fin 24 → Int // LeechMember x ∧ ∀ i, 0≤x i ∧ x i<8}
abbrev LeechParameters := Fin 2 × Fin 4096 × (Fin 23 → Fin 2)

noncomputable def parameterDecode (p : LeechParameters) : BoundedLeech := by
  have h := p.1.isLt
  have hm : (p.1.val:Int)=0 ∨ (p.1.val:Int)=1 := by omega
  let e := message_free_exact p.1.val p.2.1 p.2.2 hm
  exact ⟨Classical.choose e,(Classical.choose_spec e).1.1,(Classical.choose_spec e).1.2.1⟩

theorem parameterDecode_spec (p : LeechParameters) :
    (∀ i, (parameterDecode p).val i%2=(p.1.val:Int) ∧
      lowCoordinate ((parameterDecode p).val i) p.1.val=codeCoordinate (encode24 p.2.1.val) i) ∧
    recoverMessage (residueWord (parameterDecode p).val p.1.val)=p.2.1.val ∧
    (∀ i : Fin 23, liftCoordinate ((parameterDecode p).val ⟨i.val,by omega⟩) p.1.val=(p.2.2 i).val) := by
  have h := p.1.isLt
  have hm : (p.1.val:Int)=0 ∨ (p.1.val:Int)=1 := by omega
  have hs := (Classical.choose_spec (message_free_exact p.1.val p.2.1 p.2.2 hm)).1
  exact ⟨hs.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩
end SignalY.Leech

namespace SignalY.Leech
theorem parameterDecode_injective (p q : LeechParameters)
    (h : parameterDecode p = parameterDecode q) : p=q := by
  obtain ⟨pp,pu,pf⟩ := parameterDecode_spec p
  obtain ⟨qp,qu,qf⟩ := parameterDecode_spec q
  rw [h] at pp pu pf
  have hp : p.1=q.1 := by
    apply Fin.ext
    have e := (pp 0).1.symm.trans (qp 0).1
    omega
  rw [hp] at pu pf
  have hu : p.2.1=q.2.1 := Fin.ext (pu.symm.trans qu)
  have hf : p.2.2=q.2.2 := by
    funext i
    apply Fin.ext
    have e := (pf i).symm.trans (qf i)
    omega
  exact Prod.ext hp (Prod.ext hu hf)

theorem parameterDecode_surjective (x : BoundedLeech) :
    ∃ p : LeechParameters, parameterDecode p=x := by
  obtain ⟨m,u,f,hp,hr,hu,hf⟩ := finite_message_recovery x.val x.property.1 x.property.2
  let p : LeechParameters := (m,u,f)
  obtain ⟨dp,du,df⟩ := parameterDecode_spec p
  have hm : (m.val:Int)=0 ∨ (m.val:Int)=1 := by
    have h := m.isLt
    omega
  refine ⟨p,Subtype.ext ?_⟩
  exact golay_free_unique (parameterDecode p).val x.val m.val (encode24 u.val)
    (fun i => (f i).val) hm (parameterDecode p).property.1 x.property.1
    (parameterDecode p).property.2 x.property.2 dp hp df hf
#print axioms parameterDecode_spec
#print axioms parameterDecode_injective
#print axioms parameterDecode_surjective
end SignalY.Leech

namespace SignalY.Leech
noncomputable def parameterEncode (x : BoundedLeech) : LeechParameters :=
  Classical.choose (parameterDecode_surjective x)

theorem parameter_decode_encode (x : BoundedLeech) :
    parameterDecode (parameterEncode x)=x :=
  Classical.choose_spec (parameterDecode_surjective x)

theorem parameter_encode_decode (p : LeechParameters) :
    parameterEncode (parameterDecode p)=p :=
  parameterDecode_injective _ _ (parameter_decode_encode (parameterDecode p))

theorem parameter_cardinality_arithmetic :
    2 * 4096 * 2^23 = (2^36 : Nat) ∧
    8^24 = (2^36 : Nat)*(2^36 : Nat) := by decide
#print axioms parameter_decode_encode
#print axioms parameter_encode_decode
#print axioms parameter_cardinality_arithmetic

theorem parameter_pack_roles (m u q : Nat) (hm : m<2) (hu : u<4096) (hq : q<8388608) :
    let k := m+2*u+8192*q
    k<68719476736 ∧ k%2=m ∧ (k/2)%4096=u ∧ k/8192=q := by
  dsimp
  omega

theorem parameter_unpack_roles (k : Nat) (hk : k<68719476736) :
    k%2<2 ∧ (k/2)%4096<4096 ∧ k/8192<8388608 ∧
    k%2+2*((k/2)%4096)+8192*(k/8192)=k := by omega
#print axioms parameter_pack_roles
#print axioms parameter_unpack_roles

def freePack (f : Fin 23 → Fin 2) : Nat := bitWord (fun i => (f ⟨i%23, Nat.mod_lt _ (by decide)⟩).val) 23

theorem freePack_bound (f : Fin 23 → Fin 2) : freePack f < 2^23 := by
  apply bitWord_bound
  intro i
  have h := (f ⟨i%23,Nat.mod_lt _ (by decide)⟩).isLt
  omega

theorem freePack_test (f : Fin 23 → Fin 2) (i : Fin 23) :
    (freePack f).testBit i.val = decide ((f i).val=1) := by
  unfold freePack
  have h : ∀ j : Nat, (f ⟨j%23,Nat.mod_lt _ (by decide)⟩).val ≤ 1 := by
    intro j
    have hj := (f ⟨j%23,Nat.mod_lt _ (by decide)⟩).isLt
    omega
  rw [bitWord_test _ h]
  have ei : (⟨i.val%23,Nat.mod_lt _ (by decide)⟩ : Fin 23)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [ei]
  simp [i.isLt]
#print axioms freePack_bound
#print axioms freePack_test

def freeUnpack (q : Nat) (i : Fin 23) : Fin 2 := if q.testBit i.val then 1 else 0

theorem free_unpack_pack (f : Fin 23 → Fin 2) : freeUnpack (freePack f)=f := by
  funext i
  apply Fin.ext
  unfold freeUnpack
  rw [freePack_test]
  have h := (f i).isLt
  by_cases e : (f i).val=1
  · simp [e]
  · have ez : (f i).val=0 := by omega
    simp [ez]

theorem free_pack_unpack (q : Nat) (hq : q<2^23) : freePack (freeUnpack q)=q := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<23
  · have h := freePack_test (freeUnpack q) ⟨i,hi⟩
    change (freePack (freeUnpack q)).testBit i = decide ((freeUnpack q ⟨i,hi⟩).val=1) at h
    rw [h]
    unfold freeUnpack
    cases e : q.testBit i <;> simp [e]
  · have hb := freePack_bound (freeUnpack q)
    have hpow : 2^23 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq hpow)]
#print axioms free_unpack_pack
#print axioms free_pack_unpack

def packParameters (p : LeechParameters) : Fin (2^36) :=
  ⟨p.1.val+2*p.2.1.val+8192*freePack p.2.2, (parameter_pack_roles _ _ _ p.1.isLt p.2.1.isLt (freePack_bound _)).1⟩

def unpackParameters (k : Fin (2^36)) : LeechParameters :=
  (⟨k.val%2, (parameter_unpack_roles _ k.isLt).1⟩,
   ⟨(k.val/2)%4096, (parameter_unpack_roles _ k.isLt).2.1⟩,
   freeUnpack (k.val/8192))

theorem unpack_pack_parameters (p : LeechParameters) : unpackParameters (packParameters p)=p := by
  have h := parameter_pack_roles _ _ _ p.1.isLt p.2.1.isLt (freePack_bound p.2.2)
  apply Prod.ext
  · apply Fin.ext
    exact h.2.1
  · apply Prod.ext
    · apply Fin.ext
      exact h.2.2.1
    · change freeUnpack ((p.1.val+2*p.2.1.val+8192*freePack p.2.2)/8192) = p.2.2
      rw [h.2.2.2, free_unpack_pack]

theorem pack_unpack_parameters (k : Fin (2^36)) : packParameters (unpackParameters k)=k := by
  apply Fin.ext
  have h := parameter_unpack_roles _ k.isLt
  change k.val%2+2*((k.val/2)%4096)+8192*freePack (freeUnpack (k.val/8192))=k.val
  rw [free_pack_unpack _ h.2.2.1]
  exact h.2.2.2
#print axioms unpack_pack_parameters
#print axioms pack_unpack_parameters
end SignalY.Leech

namespace SignalY.Leech
noncomputable def carrierIndex (x : BoundedLeech) : Fin (2^36) :=
  packParameters (parameterEncode x)
noncomputable def indexCarrier (k : Fin (2^36)) : BoundedLeech :=
  parameterDecode (unpackParameters k)
theorem carrier_index_roundtrip (x : BoundedLeech) : indexCarrier (carrierIndex x)=x := by
  unfold indexCarrier carrierIndex
  rw [unpack_pack_parameters, parameter_decode_encode]
theorem index_carrier_roundtrip (k : Fin (2^36)) : carrierIndex (indexCarrier k)=k := by
  unfold carrierIndex indexCarrier
  rw [parameter_encode_decode, pack_unpack_parameters]
#print axioms carrier_index_roundtrip
#print axioms index_carrier_roundtrip
end SignalY.Leech

namespace SignalY.Leech
noncomputable def residueIndex (x : Fin 24 → Int) (hx : LeechMember x) : Fin (2^36) :=
  carrierIndex ⟨fun i => x i%8,residue_representative x hx,fun i => by change 0 ≤ x i % 8 ∧ x i % 8 < 8; omega⟩

theorem residue_index_exact (x y : Fin 24 → Int) (hx : LeechMember x) (hy : LeechMember y) :
    residueIndex x hx = residueIndex y hy ↔
      ∃ z : Fin 24 → Int, y=(fun i => x i+8*z i) := by
  rw [← residue_equivalence]
  constructor
  · intro h i
    have e := congrArg indexCarrier h
    unfold residueIndex at e
    rw [carrier_index_roundtrip,carrier_index_roundtrip] at e
    exact congrFun (congrArg Subtype.val e) i
  · intro h
    unfold residueIndex
    congr 1
    apply Subtype.ext
    exact funext h

theorem residue_index_surjective (k : Fin (2^36)) :
    ∃ x : Fin 24 → Int, ∃ hx : LeechMember x, residueIndex x hx=k := by
  let r := indexCarrier k
  refine ⟨r.val,r.property.1,?_⟩
  unfold residueIndex
  have e : (⟨fun i => r.val i%8,residue_representative r.val r.property.1,fun i => by change 0 ≤ r.val i % 8 ∧ r.val i % 8 < 8; omega⟩ : BoundedLeech)=r := by
    apply Subtype.ext
    funext i
    have h := r.property.2 i
    change r.val i % 8 = r.val i
    omega
  rw [e]
  exact index_carrier_roundtrip k
#print axioms residue_index_exact
#print axioms residue_index_surjective
end SignalY.Leech
