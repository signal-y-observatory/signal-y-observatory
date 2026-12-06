import AuditRepoSection881

namespace SignalY.ExtensionIntervalAudit
abbrev Chain := Nat × Nat × Nat
def adjacent (a b : Chain) : Bool :=
  (if a.1 == b.1 then 0 else 1) +
  (if a.2.1 == b.2.1 then 0 else 1) +
  (if a.2.2 == b.2.2 then 0 else 1) == (1 : Nat)
def grow (all reached : List Chain) : List Chain :=
  all.filter (fun c => reached.contains c || reached.any (fun d => adjacent d c))
def reach (all : List Chain) : Nat → List Chain → List Chain
  | 0, reached => reached
  | n+1, reached => reach all n (grow all reached)
def rootChain : Chain := (3,15,255)
private theorem root_member : rootChain ∈ maximalChains := by
  change (3,15,255) ∈ maximalChains
  apply (maximal_chain_mem_iff 3 15 255).mpr
  refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), by decide⟩,
    List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), by decide⟩,
    List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩

theorem root_valid : maximalChains.contains rootChain = true :=
  List.contains_iff_mem.mpr root_member
theorem adjacency_symmetric (a b : Chain) : adjacent a b = adjacent b a := by
  simp [adjacent, BEq.comm]
#print axioms root_valid
#print axioms adjacency_symmetric
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
-- Section 886: derive adjacency exclusively from the retained subgroup positions.
def chainArray : Array Chain := maximalChains.toArray
def neighborMasks : Array Nat :=
  chainArray.map (fun c =>
    (List.range chainArray.size).foldl (fun mask i =>
      if adjacent c chainArray[i]! then mask ||| (1 <<< i) else mask) 0)
def reachMaskStep (neighbors : Array Nat) (mask : Nat) : Nat :=
  (List.range neighbors.size).foldl (fun acc i =>
    if mask.testBit i then acc ||| neighbors[i]! else acc) mask
def reachMask (neighbors : Array Nat) : Nat → Nat → Nat
  | 0, mask => mask
  | n+1, mask => reachMask neighbors n (reachMaskStep neighbors mask)
-- The carrier cardinality is proved in Section 881. Store it here so masks
-- need not construct the full flag array just to read its width.
def fullMask : Nat := (2 : Nat) ^ 315 - 1
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit.FlagReplay

private def subgroupAt (s : Nat) : Bool := decide (s < 65536) && subgroup s
private def chainOK (c : Chain) : Bool :=
  subgroupAt c.1 && subgroupAt c.2.1 && subgroupAt c.2.2 &&
    (dimension c.1 == 1) && (dimension c.2.1 == 2) && (dimension c.2.2 == 3) &&
    included c.1 c.2.1 && included c.2.1 c.2.2

private theorem subgroupAt_sound (s : Nat) (h : subgroupAt s = true) : s ∈ subgroups := by
  obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp h
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (of_decide_eq_true hw),hs⟩

private theorem chainOK_sound (c : Chain) (h : chainOK c = true) : c ∈ maximalChains := by
  rcases c with ⟨a,b,c⟩
  simp only [chainOK, Bool.and_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,ra⟩,rb⟩,rc⟩,hab⟩,hbc⟩ := h
  exact (maximal_chain_mem_iff a b c).mpr ⟨subgroupAt_sound _ ha,subgroupAt_sound _ hb,
    subgroupAt_sound _ hc,ra,rb,rc,hab,hbc⟩

private def afterLayer (past : List Chain) (edges : List (Chain × Chain)) : List Chain :=
  past ++ edges.map Prod.snd

private def layerOK (past : List Chain) (edges : List (Chain × Chain)) : Bool :=
  edges.all (fun e => past.contains e.1 && adjacent e.1 e.2 && chainOK e.2)

private def replay (past : List Chain) : List (List (Chain × Chain)) → List Chain
  | [] => past
  | e::es => replay (afterLayer past e) es

private def replayOK (past : List Chain) : List (List (Chain × Chain)) → Bool
  | [] => true
  | e::es => layerOK past e && replayOK (afterLayer past e) es

private theorem layer_valid (past : List Chain) (edges : List (Chain × Chain))
    (hp : ∀ c ∈ past, c ∈ maximalChains) (he : layerOK past edges = true) :
    ∀ c ∈ afterLayer past edges, c ∈ maximalChains := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hp c hc
  · obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hc
    have h := List.all_eq_true.mp he e hm
    exact chainOK_sound e.2 (Bool.and_eq_true_iff.mp h).2

private theorem layer_reached (past reached : List Chain) (edges : List (Chain × Chain))
    (hp : ∀ c ∈ past, c ∈ maximalChains) (hr : ∀ c ∈ past, c ∈ reached)
    (he : layerOK past edges = true) :
    ∀ c ∈ afterLayer past edges, c ∈ grow maximalChains reached := by
  intro c hc
  apply List.mem_filter.mpr
  refine ⟨layer_valid past edges hp he c hc, ?_⟩
  apply Bool.or_eq_true_iff.mpr
  rcases List.mem_append.mp hc with hc | hc
  · exact Or.inl (List.contains_iff_mem.mpr (hr c hc))
  · obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hc
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp he e hm)).1
    obtain ⟨hprev,hadj⟩ := Bool.and_eq_true_iff.mp h
    exact Or.inr (List.any_eq_true.mpr ⟨e.1,hr e.1 (List.contains_iff_mem.mp hprev),hadj⟩)

private theorem replay_sound (layers : List (List (Chain × Chain))) (past reached : List Chain)
    (hp : ∀ c ∈ past, c ∈ maximalChains) (hr : ∀ c ∈ past, c ∈ reached)
    (h : replayOK past layers = true) :
    ∀ c ∈ replay past layers, c ∈ maximalChains ∧
      c ∈ reach maximalChains layers.length reached := by
  induction layers generalizing past reached with
  | nil => exact fun c hc => ⟨hp c hc,hr c hc⟩
  | cons e es ih =>
    have he := Bool.and_eq_true_iff.mp h
    exact ih _ _ (layer_valid _ _ hp he.1) (layer_reached _ _ _ hp hr he.1) he.2

-- Count completeness from a duplicate-free subset of the same cardinality,
-- without running the legacy graph search in the kernel.
theorem equal_length_cover {l r : List Chain} (hN : l.Nodup)
    (hs : ∀ x ∈ l, x ∈ r) (hr : r.Nodup) (he : l.length = r.length) :
    ∀ x ∈ r, x ∈ l := by
  let p := fun x : Chain => l.contains x
  have hp : (r.filter p).Perm l := by
    apply (List.perm_ext_iff_of_nodup (hr.filter p) hN).mpr
    intro x
    constructor
    · intro hx
      exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2
    · intro hx
      exact List.mem_filter.mpr ⟨hs x hx,List.contains_iff_mem.mpr hx⟩
  have hl := List.length_filter_eq_length_iff.mp (hp.length_eq.trans he)
  exact fun x hx => List.contains_iff_mem.mp (hl x hx)

private theorem flatMap_key_nodup {α β : Type} (l : List α) (f : α → List β) (key : β → α)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (hk : ∀ a ∈ l, ∀ b ∈ f a, key b = a) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hnd := List.nodup_cons.mp hl
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨hf a (by simp),
      ih hnd.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        (fun x hx => hk x (List.mem_cons_of_mem _ hx)), ?_⟩
    intro x hx y hy he
    obtain ⟨b,hb,hby⟩ := List.mem_flatMap.mp hy
    have h : a = b := (hk a (by simp) x hx).symm.trans
      ((congrArg key he).trans (hk b (List.mem_cons_of_mem _ hb) y hby))
    exact hnd.1 (h.symm ▸ hb)

private theorem subgroups_nodup : subgroups.Nodup :=
  (List.nodup_range (n := 65536)).filter _

theorem maximalChains_nodup : maximalChains.Nodup := by
  unfold maximalChains
  apply flatMap_key_nodup _ _ (fun c : Chain => c.1) (subgroups_nodup.filter _)
  · intro a _
    apply flatMap_key_nodup _ _ (fun c : Chain => c.2.1) (subgroups_nodup.filter _)
    · intro b _
      apply List.pairwise_map.mpr
      exact (subgroups_nodup.filter _).imp
        (fun h e => h (congrArg (fun c : Chain => c.2.2) e))
    · intro b _ c hc
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      rfl
  · intro a _ c hc
    obtain ⟨b,_,hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
    rfl

-- One recorded predecessor per non-root flag, grouped by replay depth.
private def rootLayer1 : List (Chain × Chain) :=
  [
    ((3, 15, 255), (3, 15, 3855)),
    ((3, 15, 255), (3, 15, 61455)),
    ((3, 15, 255), (3, 51, 255)),
    ((3, 15, 255), (3, 195, 255)),
    ((3, 15, 255), (5, 15, 255)),
    ((3, 15, 255), (9, 15, 255))]
private def rootLayer2 : List (Chain × Chain) :=
  [
    ((3, 15, 3855), (3, 771, 3855)),
    ((3, 15, 3855), (3, 3075, 3855)),
    ((3, 15, 3855), (5, 15, 3855)),
    ((3, 15, 3855), (9, 15, 3855)),
    ((3, 15, 61455), (3, 12291, 61455)),
    ((3, 15, 61455), (3, 49155, 61455)),
    ((3, 15, 61455), (5, 15, 61455)),
    ((3, 15, 61455), (9, 15, 61455)),
    ((3, 51, 255), (3, 51, 13107)),
    ((3, 51, 255), (3, 51, 52275)),
    ((3, 51, 255), (17, 51, 255)),
    ((3, 51, 255), (33, 51, 255)),
    ((3, 195, 255), (3, 195, 15555)),
    ((3, 195, 255), (3, 195, 50115)),
    ((3, 195, 255), (65, 195, 255)),
    ((3, 195, 255), (129, 195, 255)),
    ((5, 15, 255), (5, 85, 255)),
    ((5, 15, 255), (5, 165, 255)),
    ((9, 15, 255), (9, 105, 255)),
    ((9, 15, 255), (9, 153, 255))]
private def rootLayer3 : List (Chain × Chain) :=
  [
    ((3, 771, 3855), (3, 771, 13107)),
    ((3, 771, 3855), (3, 771, 50115)),
    ((3, 771, 3855), (257, 771, 3855)),
    ((3, 771, 3855), (513, 771, 3855)),
    ((3, 3075, 3855), (3, 3075, 15555)),
    ((3, 3075, 3855), (3, 3075, 52275)),
    ((3, 3075, 3855), (1025, 3075, 3855)),
    ((3, 3075, 3855), (2049, 3075, 3855)),
    ((5, 15, 3855), (5, 1285, 3855)),
    ((5, 15, 3855), (5, 2565, 3855)),
    ((9, 15, 3855), (9, 1545, 3855)),
    ((9, 15, 3855), (9, 2313, 3855)),
    ((3, 12291, 61455), (3, 12291, 13107)),
    ((3, 12291, 61455), (3, 12291, 15555)),
    ((3, 12291, 61455), (4097, 12291, 61455)),
    ((3, 12291, 61455), (8193, 12291, 61455)),
    ((3, 49155, 61455), (3, 49155, 50115)),
    ((3, 49155, 61455), (3, 49155, 52275)),
    ((3, 49155, 61455), (16385, 49155, 61455)),
    ((3, 49155, 61455), (32769, 49155, 61455)),
    ((5, 15, 61455), (5, 20485, 61455)),
    ((5, 15, 61455), (5, 40965, 61455)),
    ((9, 15, 61455), (9, 24585, 61455)),
    ((9, 15, 61455), (9, 36873, 61455)),
    ((3, 51, 13107), (17, 51, 13107)),
    ((3, 51, 13107), (33, 51, 13107)),
    ((3, 51, 52275), (17, 51, 52275)),
    ((3, 51, 52275), (33, 51, 52275)),
    ((17, 51, 255), (17, 85, 255)),
    ((17, 51, 255), (17, 153, 255)),
    ((33, 51, 255), (33, 105, 255)),
    ((33, 51, 255), (33, 165, 255)),
    ((3, 195, 15555), (65, 195, 15555)),
    ((3, 195, 15555), (129, 195, 15555)),
    ((3, 195, 50115), (65, 195, 50115)),
    ((3, 195, 50115), (129, 195, 50115)),
    ((65, 195, 255), (65, 85, 255)),
    ((65, 195, 255), (65, 105, 255)),
    ((129, 195, 255), (129, 153, 255)),
    ((129, 195, 255), (129, 165, 255)),
    ((5, 85, 255), (5, 85, 21845)),
    ((5, 85, 255), (5, 85, 43605)),
    ((5, 165, 255), (5, 165, 23205)),
    ((5, 165, 255), (5, 165, 42405)),
    ((9, 105, 255), (9, 105, 26985)),
    ((9, 105, 255), (9, 105, 38505)),
    ((9, 153, 255), (9, 153, 26265)),
    ((9, 153, 255), (9, 153, 39321))]
private def rootLayer4 : List (Chain × Chain) :=
  [
    ((3, 771, 13107), (257, 771, 13107)),
    ((3, 771, 13107), (513, 771, 13107)),
    ((3, 771, 50115), (257, 771, 50115)),
    ((3, 771, 50115), (513, 771, 50115)),
    ((257, 771, 3855), (257, 1285, 3855)),
    ((257, 771, 3855), (257, 2313, 3855)),
    ((513, 771, 3855), (513, 1545, 3855)),
    ((513, 771, 3855), (513, 2565, 3855)),
    ((3, 3075, 15555), (1025, 3075, 15555)),
    ((3, 3075, 15555), (2049, 3075, 15555)),
    ((3, 3075, 52275), (1025, 3075, 52275)),
    ((3, 3075, 52275), (2049, 3075, 52275)),
    ((1025, 3075, 3855), (1025, 1285, 3855)),
    ((1025, 3075, 3855), (1025, 1545, 3855)),
    ((2049, 3075, 3855), (2049, 2313, 3855)),
    ((2049, 3075, 3855), (2049, 2565, 3855)),
    ((5, 1285, 3855), (5, 1285, 21845)),
    ((5, 1285, 3855), (5, 1285, 42405)),
    ((5, 2565, 3855), (5, 2565, 23205)),
    ((5, 2565, 3855), (5, 2565, 43605)),
    ((9, 1545, 3855), (9, 1545, 26265)),
    ((9, 1545, 3855), (9, 1545, 38505)),
    ((9, 2313, 3855), (9, 2313, 26985)),
    ((9, 2313, 3855), (9, 2313, 39321)),
    ((3, 12291, 13107), (4097, 12291, 13107)),
    ((3, 12291, 13107), (8193, 12291, 13107)),
    ((3, 12291, 15555), (4097, 12291, 15555)),
    ((3, 12291, 15555), (8193, 12291, 15555)),
    ((4097, 12291, 61455), (4097, 20485, 61455)),
    ((4097, 12291, 61455), (4097, 36873, 61455)),
    ((8193, 12291, 61455), (8193, 24585, 61455)),
    ((8193, 12291, 61455), (8193, 40965, 61455)),
    ((3, 49155, 50115), (16385, 49155, 50115)),
    ((3, 49155, 50115), (32769, 49155, 50115)),
    ((3, 49155, 52275), (16385, 49155, 52275)),
    ((3, 49155, 52275), (32769, 49155, 52275)),
    ((16385, 49155, 61455), (16385, 20485, 61455)),
    ((16385, 49155, 61455), (16385, 24585, 61455)),
    ((32769, 49155, 61455), (32769, 36873, 61455)),
    ((32769, 49155, 61455), (32769, 40965, 61455)),
    ((5, 20485, 61455), (5, 20485, 21845)),
    ((5, 20485, 61455), (5, 20485, 23205)),
    ((5, 40965, 61455), (5, 40965, 42405)),
    ((5, 40965, 61455), (5, 40965, 43605)),
    ((9, 24585, 61455), (9, 24585, 26265)),
    ((9, 24585, 61455), (9, 24585, 26985)),
    ((9, 36873, 61455), (9, 36873, 38505)),
    ((9, 36873, 61455), (9, 36873, 39321)),
    ((17, 51, 13107), (17, 4369, 13107)),
    ((17, 51, 13107), (17, 8721, 13107)),
    ((33, 51, 13107), (33, 4641, 13107)),
    ((33, 51, 13107), (33, 8481, 13107)),
    ((17, 51, 52275), (17, 17425, 52275)),
    ((17, 51, 52275), (17, 34833, 52275)),
    ((33, 51, 52275), (33, 18465, 52275)),
    ((33, 51, 52275), (33, 33825, 52275)),
    ((17, 85, 255), (17, 85, 21845)),
    ((17, 85, 255), (17, 85, 43605)),
    ((17, 153, 255), (17, 153, 26265)),
    ((17, 153, 255), (17, 153, 39321)),
    ((33, 105, 255), (33, 105, 26985)),
    ((33, 105, 255), (33, 105, 38505)),
    ((33, 165, 255), (33, 165, 23205)),
    ((33, 165, 255), (33, 165, 42405)),
    ((65, 195, 15555), (65, 5185, 15555)),
    ((65, 195, 15555), (65, 10305, 15555)),
    ((129, 195, 15555), (129, 6273, 15555)),
    ((129, 195, 15555), (129, 9345, 15555)),
    ((65, 195, 50115), (65, 16705, 50115)),
    ((65, 195, 50115), (65, 33345, 50115)),
    ((129, 195, 50115), (129, 17025, 50115)),
    ((129, 195, 50115), (129, 33153, 50115)),
    ((65, 85, 255), (65, 85, 21845)),
    ((65, 85, 255), (65, 85, 43605)),
    ((65, 105, 255), (65, 105, 26985)),
    ((65, 105, 255), (65, 105, 38505)),
    ((129, 153, 255), (129, 153, 26265)),
    ((129, 153, 255), (129, 153, 39321)),
    ((129, 165, 255), (129, 165, 23205)),
    ((129, 165, 255), (129, 165, 42405))]
private def rootLayer5 : List (Chain × Chain) :=
  [
    ((257, 771, 13107), (257, 4369, 13107)),
    ((257, 771, 13107), (257, 8481, 13107)),
    ((513, 771, 13107), (513, 4641, 13107)),
    ((513, 771, 13107), (513, 8721, 13107)),
    ((257, 771, 50115), (257, 16705, 50115)),
    ((257, 771, 50115), (257, 33153, 50115)),
    ((513, 771, 50115), (513, 17025, 50115)),
    ((513, 771, 50115), (513, 33345, 50115)),
    ((257, 1285, 3855), (257, 1285, 21845)),
    ((257, 1285, 3855), (257, 1285, 42405)),
    ((257, 2313, 3855), (257, 2313, 26985)),
    ((257, 2313, 3855), (257, 2313, 39321)),
    ((513, 1545, 3855), (513, 1545, 26265)),
    ((513, 1545, 3855), (513, 1545, 38505)),
    ((513, 2565, 3855), (513, 2565, 23205)),
    ((513, 2565, 3855), (513, 2565, 43605)),
    ((1025, 3075, 15555), (1025, 5185, 15555)),
    ((1025, 3075, 15555), (1025, 9345, 15555)),
    ((2049, 3075, 15555), (2049, 6273, 15555)),
    ((2049, 3075, 15555), (2049, 10305, 15555)),
    ((1025, 3075, 52275), (1025, 17425, 52275)),
    ((1025, 3075, 52275), (1025, 33825, 52275)),
    ((2049, 3075, 52275), (2049, 18465, 52275)),
    ((2049, 3075, 52275), (2049, 34833, 52275)),
    ((1025, 1285, 3855), (1025, 1285, 21845)),
    ((1025, 1285, 3855), (1025, 1285, 42405)),
    ((1025, 1545, 3855), (1025, 1545, 26265)),
    ((1025, 1545, 3855), (1025, 1545, 38505)),
    ((2049, 2313, 3855), (2049, 2313, 26985)),
    ((2049, 2313, 3855), (2049, 2313, 39321)),
    ((2049, 2565, 3855), (2049, 2565, 23205)),
    ((2049, 2565, 3855), (2049, 2565, 43605)),
    ((4097, 12291, 13107), (4097, 4369, 13107)),
    ((4097, 12291, 13107), (4097, 4641, 13107)),
    ((8193, 12291, 13107), (8193, 8481, 13107)),
    ((8193, 12291, 13107), (8193, 8721, 13107)),
    ((4097, 12291, 15555), (4097, 5185, 15555)),
    ((4097, 12291, 15555), (4097, 6273, 15555)),
    ((8193, 12291, 15555), (8193, 9345, 15555)),
    ((8193, 12291, 15555), (8193, 10305, 15555)),
    ((4097, 20485, 61455), (4097, 20485, 21845)),
    ((4097, 20485, 61455), (4097, 20485, 23205)),
    ((4097, 36873, 61455), (4097, 36873, 38505)),
    ((4097, 36873, 61455), (4097, 36873, 39321)),
    ((8193, 24585, 61455), (8193, 24585, 26265)),
    ((8193, 24585, 61455), (8193, 24585, 26985)),
    ((8193, 40965, 61455), (8193, 40965, 42405)),
    ((8193, 40965, 61455), (8193, 40965, 43605)),
    ((16385, 49155, 50115), (16385, 16705, 50115)),
    ((16385, 49155, 50115), (16385, 17025, 50115)),
    ((32769, 49155, 50115), (32769, 33153, 50115)),
    ((32769, 49155, 50115), (32769, 33345, 50115)),
    ((16385, 49155, 52275), (16385, 17425, 52275)),
    ((16385, 49155, 52275), (16385, 18465, 52275)),
    ((32769, 49155, 52275), (32769, 33825, 52275)),
    ((32769, 49155, 52275), (32769, 34833, 52275)),
    ((16385, 20485, 61455), (16385, 20485, 21845)),
    ((16385, 20485, 61455), (16385, 20485, 23205)),
    ((16385, 24585, 61455), (16385, 24585, 26265)),
    ((16385, 24585, 61455), (16385, 24585, 26985)),
    ((32769, 36873, 61455), (32769, 36873, 38505)),
    ((32769, 36873, 61455), (32769, 36873, 39321)),
    ((32769, 40965, 61455), (32769, 40965, 42405)),
    ((32769, 40965, 61455), (32769, 40965, 43605)),
    ((17, 4369, 13107), (17, 4369, 21845)),
    ((17, 4369, 13107), (17, 4369, 39321)),
    ((17, 8721, 13107), (17, 8721, 26265)),
    ((17, 8721, 13107), (17, 8721, 43605)),
    ((33, 4641, 13107), (33, 4641, 23205)),
    ((33, 4641, 13107), (33, 4641, 38505)),
    ((33, 8481, 13107), (33, 8481, 26985)),
    ((33, 8481, 13107), (33, 8481, 42405)),
    ((17, 17425, 52275), (17, 17425, 21845)),
    ((17, 17425, 52275), (17, 17425, 26265)),
    ((17, 34833, 52275), (17, 34833, 39321)),
    ((17, 34833, 52275), (17, 34833, 43605)),
    ((33, 18465, 52275), (33, 18465, 23205)),
    ((33, 18465, 52275), (33, 18465, 26985)),
    ((33, 33825, 52275), (33, 33825, 38505)),
    ((33, 33825, 52275), (33, 33825, 42405)),
    ((65, 5185, 15555), (65, 5185, 21845)),
    ((65, 5185, 15555), (65, 5185, 38505)),
    ((65, 10305, 15555), (65, 10305, 26985)),
    ((65, 10305, 15555), (65, 10305, 43605)),
    ((129, 6273, 15555), (129, 6273, 23205)),
    ((129, 6273, 15555), (129, 6273, 39321)),
    ((129, 9345, 15555), (129, 9345, 26265)),
    ((129, 9345, 15555), (129, 9345, 42405)),
    ((65, 16705, 50115), (65, 16705, 21845)),
    ((65, 16705, 50115), (65, 16705, 26985)),
    ((65, 33345, 50115), (65, 33345, 38505)),
    ((65, 33345, 50115), (65, 33345, 43605)),
    ((129, 17025, 50115), (129, 17025, 23205)),
    ((129, 17025, 50115), (129, 17025, 26265)),
    ((129, 33153, 50115), (129, 33153, 39321)),
    ((129, 33153, 50115), (129, 33153, 42405))]
private def rootLayer6 : List (Chain × Chain) :=
  [
    ((257, 4369, 13107), (257, 4369, 21845)),
    ((257, 4369, 13107), (257, 4369, 39321)),
    ((257, 8481, 13107), (257, 8481, 26985)),
    ((257, 8481, 13107), (257, 8481, 42405)),
    ((513, 4641, 13107), (513, 4641, 23205)),
    ((513, 4641, 13107), (513, 4641, 38505)),
    ((513, 8721, 13107), (513, 8721, 26265)),
    ((513, 8721, 13107), (513, 8721, 43605)),
    ((257, 16705, 50115), (257, 16705, 21845)),
    ((257, 16705, 50115), (257, 16705, 26985)),
    ((257, 33153, 50115), (257, 33153, 39321)),
    ((257, 33153, 50115), (257, 33153, 42405)),
    ((513, 17025, 50115), (513, 17025, 23205)),
    ((513, 17025, 50115), (513, 17025, 26265)),
    ((513, 33345, 50115), (513, 33345, 38505)),
    ((513, 33345, 50115), (513, 33345, 43605)),
    ((1025, 5185, 15555), (1025, 5185, 21845)),
    ((1025, 5185, 15555), (1025, 5185, 38505)),
    ((1025, 9345, 15555), (1025, 9345, 26265)),
    ((1025, 9345, 15555), (1025, 9345, 42405)),
    ((2049, 6273, 15555), (2049, 6273, 23205)),
    ((2049, 6273, 15555), (2049, 6273, 39321)),
    ((2049, 10305, 15555), (2049, 10305, 26985)),
    ((2049, 10305, 15555), (2049, 10305, 43605)),
    ((1025, 17425, 52275), (1025, 17425, 21845)),
    ((1025, 17425, 52275), (1025, 17425, 26265)),
    ((1025, 33825, 52275), (1025, 33825, 38505)),
    ((1025, 33825, 52275), (1025, 33825, 42405)),
    ((2049, 18465, 52275), (2049, 18465, 23205)),
    ((2049, 18465, 52275), (2049, 18465, 26985)),
    ((2049, 34833, 52275), (2049, 34833, 39321)),
    ((2049, 34833, 52275), (2049, 34833, 43605)),
    ((4097, 4369, 13107), (4097, 4369, 21845)),
    ((4097, 4369, 13107), (4097, 4369, 39321)),
    ((4097, 4641, 13107), (4097, 4641, 23205)),
    ((4097, 4641, 13107), (4097, 4641, 38505)),
    ((8193, 8481, 13107), (8193, 8481, 26985)),
    ((8193, 8481, 13107), (8193, 8481, 42405)),
    ((8193, 8721, 13107), (8193, 8721, 26265)),
    ((8193, 8721, 13107), (8193, 8721, 43605)),
    ((4097, 5185, 15555), (4097, 5185, 21845)),
    ((4097, 5185, 15555), (4097, 5185, 38505)),
    ((4097, 6273, 15555), (4097, 6273, 23205)),
    ((4097, 6273, 15555), (4097, 6273, 39321)),
    ((8193, 9345, 15555), (8193, 9345, 26265)),
    ((8193, 9345, 15555), (8193, 9345, 42405)),
    ((8193, 10305, 15555), (8193, 10305, 26985)),
    ((8193, 10305, 15555), (8193, 10305, 43605)),
    ((16385, 16705, 50115), (16385, 16705, 21845)),
    ((16385, 16705, 50115), (16385, 16705, 26985)),
    ((16385, 17025, 50115), (16385, 17025, 23205)),
    ((16385, 17025, 50115), (16385, 17025, 26265)),
    ((32769, 33153, 50115), (32769, 33153, 39321)),
    ((32769, 33153, 50115), (32769, 33153, 42405)),
    ((32769, 33345, 50115), (32769, 33345, 38505)),
    ((32769, 33345, 50115), (32769, 33345, 43605)),
    ((16385, 17425, 52275), (16385, 17425, 21845)),
    ((16385, 17425, 52275), (16385, 17425, 26265)),
    ((16385, 18465, 52275), (16385, 18465, 23205)),
    ((16385, 18465, 52275), (16385, 18465, 26985)),
    ((32769, 33825, 52275), (32769, 33825, 38505)),
    ((32769, 33825, 52275), (32769, 33825, 42405)),
    ((32769, 34833, 52275), (32769, 34833, 39321)),
    ((32769, 34833, 52275), (32769, 34833, 43605))]
private def rootLayers : List (List (Chain × Chain)) := [rootLayer1, rootLayer2, rootLayer3, rootLayer4, rootLayer5, rootLayer6]

private def rootSeen : List Chain := replay [rootChain] rootLayers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem root_check : replayOK [rootChain] rootLayers = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem rootSeen_nodup : rootSeen.Nodup := by decide

set_option maxRecDepth 8192 in
private theorem rootSeen_length : rootSeen.length = 315 := by decide

private theorem root_replay_sound_all (c : Chain) (hc : c ∈ rootSeen) :
    c ∈ maximalChains ∧ c ∈ reach maximalChains 6 [rootChain] := by
  have hv : ∀ x ∈ [rootChain], x ∈ maximalChains := by
    intro x hx
    have h := List.mem_singleton.mp hx
    subst x
    exact List.contains_iff_mem.mp root_valid
  exact replay_sound rootLayers [rootChain] [rootChain] hv (fun _ hx => hx) root_check c hc

private theorem rootSeen_covers (c : Chain) (hc : c ∈ maximalChains) : c ∈ rootSeen :=
  equal_length_cover rootSeen_nodup
    (fun x hx => (root_replay_sound_all x hx).1) maximalChains_nodup
    (rootSeen_length.trans maximal_chain_count.symm) c hc

theorem root_replay_complete (c : Chain) (hc : c ∈ maximalChains) :
    c ∈ reach maximalChains 6 [rootChain] :=
  (root_replay_sound_all c (rootSeen_covers c hc)).2

/-- Exact witnesses introduced at each of the seven stages of root replay. -/
def rootShell : Nat → List Chain
  | 0 => [rootChain]
  | 1 => rootLayer1.map Prod.snd
  | 2 => rootLayer2.map Prod.snd
  | 3 => rootLayer3.map Prod.snd
  | 4 => rootLayer4.map Prod.snd
  | 5 => rootLayer5.map Prod.snd
  | 6 => rootLayer6.map Prod.snd
  | _ => []

set_option maxRecDepth 8192 in
private theorem rootSeen_shells : rootSeen = (List.range 7).flatMap rootShell := by decide

theorem rootShell_covers (c : Chain) (hc : c ∈ maximalChains) :
    ∃ i < 7, c ∈ rootShell i := by
  have hmem : c ∈ (List.range 7).flatMap rootShell := rootSeen_shells ▸ rootSeen_covers c hc
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hmem
  exact ⟨i,List.mem_range.mp hi,hm⟩

theorem rootShell_sound (i : Nat) (hi : i < 7) (c : Chain) (hc : c ∈ rootShell i) :
    c ∈ maximalChains ∧ c ∈ reach maximalChains 6 [rootChain] := by
  apply root_replay_sound_all
  rw [rootSeen_shells]
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hc⟩

/-- Replay prefixes preserve the exact witnesses introduced so far. -/
def rootPrefix (n : Nat) : List Chain := (List.range (n+1)).flatMap rootShell

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem prefix_certificate (n : Nat) (hn : n ≤ 6) :
    replay [rootChain] (rootLayers.take n) = rootPrefix n ∧
    replayOK [rootChain] (rootLayers.take n) = true ∧
    (rootLayers.take n).length = n ∧ (rootPrefix n).Nodup := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prefix_nodup (n : Nat) (hn : n ≤ 6) : (rootPrefix n).Nodup :=
  (prefix_certificate n hn).2.2.2

theorem prefix_sound (n : Nat) (hn : n ≤ 6) (c : Chain) (hc : c ∈ rootPrefix n) :
    c ∈ maximalChains ∧ c ∈ reach maximalChains n [rootChain] := by
  obtain ⟨hr,hok,hl,_⟩ := prefix_certificate n hn
  have h := replay_sound (rootLayers.take n) [rootChain] [rootChain]
    (fun x hx => (List.mem_singleton.mp hx).symm ▸ root_member)
    (fun _ hx => hx) hok c (hr.symm ▸ hc)
  rwa [hl] at h

theorem shell_reachable (i : Nat) (hi : i ≤ 6) (c : Chain) (hc : c ∈ rootShell i) :
    c ∈ reach maximalChains i [rootChain] :=
  (prefix_sound i hi c (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),hc⟩)).2

theorem root_catalogue (c : Chain) : c ∈ rootPrefix 6 ↔ c ∈ maximalChains := by
  constructor
  · exact fun h => (prefix_sound 6 (by omega) c h).1
  · intro h
    obtain ⟨i,hi,hm⟩ := rootShell_covers c h
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hm⟩

#print axioms maximalChains_nodup
#print axioms root_replay_complete
end SignalY.ExtensionIntervalAudit.FlagReplay

namespace SignalY.ExtensionIntervalAudit

theorem chain_connectivity_certificate :
    maximalChains.all (fun c => (reach maximalChains 6 [rootChain]).contains c) = true :=
  List.all_eq_true.mpr (fun c hc => List.contains_iff_mem.mpr (FlagReplay.root_replay_complete c hc))

#print axioms chain_connectivity_certificate
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit.FlagNeighbors
open BinaryDimension IntervalOrbit

private theorem bottom_subgroup : 1 ∈ subgroups :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), by decide⟩

private theorem bottom_rank : dimension 1 = 0 := by decide

private theorem bottom_contained {s : Nat} (hs : s ∈ subgroups) : Contained 1 s := by
  intro x hx
  have h := member_bit hx
  change (2 ^ 0).testBit x = true at h
  rw [Nat.testBit_two_pow] at h
  have e : 0 = x := of_decide_eq_true h
  exact e ▸ zero_mem hs

private theorem inter_iff (s t u : Nat) :
    u ∈ intermediates s t ↔ u ∈ subgroups ∧ included s u = true ∧
      included u t = true ∧ dimension u = dimension s + 1 := by
  simp only [intermediates, List.mem_filter, Bool.and_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨h,⟨⟨i,j⟩,r⟩⟩
    exact ⟨h,i,j,r⟩
  · rintro ⟨h,i,j,r⟩
    exact ⟨h,⟨⟨i,j⟩,r⟩⟩

private theorem alternatives_nodup (s t u : Nat) :
    ((intermediates s t).erase u).Nodup :=
  ((List.nodup_range (n := 65536)).filter _ |>.filter _).erase _

private theorem alternatives_mem (s t u x : Nat) :
    x ∈ (intermediates s t).erase u ↔ x ≠ u ∧ x ∈ intermediates s t :=
  List.Nodup.mem_erase_iff ((List.nodup_range (n := 65536)).filter _ |>.filter _)

theorem adjacent_iff (a b c x y z : Nat) :
    adjacent (a,b,c) (x,y,z) = true ↔
      (x ≠ a ∧ y = b ∧ z = c) ∨ (x = a ∧ y ≠ b ∧ z = c) ∨
      (x = a ∧ y = b ∧ z ≠ c) := by
  by_cases h₁ : x = a <;> by_cases h₂ : y = b <;> by_cases h₃ : z = c <;>
    simp [adjacent, h₁, h₂, h₃, Ne.symm, Eq.symm]

/-- Read the retained ranks on either side of each changed position. -/
def slots (a b c : Nat) : List Chain :=
  (((intermediates 1 b).erase a).map (fun x => (x,b,c))) ++
  (((intermediates a c).erase b).map (fun y => (a,y,c))) ++
  (((intermediates b 65535).erase c).map (fun z => (a,b,z)))

private theorem slots_nodup (a b c : Nat) : (slots a b c).Nodup := by
  unfold slots
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.pairwise_map.mpr ((alternatives_nodup 1 b a).imp
      (fun h e => h (congrArg (fun p : Chain => p.1) e)))
  · exact List.pairwise_map.mpr ((alternatives_nodup a c b).imp
      (fun h e => h (congrArg (fun p : Chain => p.2.1) e)))
  · intro p hp q hq e
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
    exact ((alternatives_mem ..).mp hx).1 (congrArg (fun p : Chain => p.1) e)
  · exact List.pairwise_map.mpr ((alternatives_nodup b 65535 c).imp
      (fun h e => h (congrArg (fun p : Chain => p.2.2) e)))
  · intro p hp q hq e
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact ((alternatives_mem ..).mp hx).1 (congrArg (fun p : Chain => p.1) e)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      exact ((alternatives_mem ..).mp hy).1 (congrArg (fun p : Chain => p.2.1) e)

theorem slots_exact (a b c : Nat) (h : (a,b,c) ∈ maximalChains) (p : Chain) :
    p ∈ slots a b c ↔ p ∈ maximalChains ∧ adjacent (a,b,c) p = true := by
  obtain ⟨ha,hb,hc,ra,rb,rc,hab,hbc⟩ := (maximal_chain_mem_iff a b c).mp h
  constructor
  · intro hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
        obtain ⟨ne,hx⟩ := (alternatives_mem ..).mp hx
        obtain ⟨hs,_,hi,hr⟩ := (inter_iff ..).mp hx
        exact ⟨(maximal_chain_mem_iff ..).mpr ⟨hs,hb,hc,by simpa [bottom_rank] using hr,rb,rc,hi,hbc⟩,
          (adjacent_iff ..).mpr (Or.inl ⟨ne,rfl,rfl⟩)⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
        obtain ⟨ne,hy⟩ := (alternatives_mem ..).mp hy
        obtain ⟨hs,hi,hj,hr⟩ := (inter_iff ..).mp hy
        exact ⟨(maximal_chain_mem_iff ..).mpr ⟨ha,hs,hc,ra,by simpa [ra] using hr,rc,hi,hj⟩,
          (adjacent_iff ..).mpr (Or.inr (Or.inl ⟨rfl,ne,rfl⟩))⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
      obtain ⟨ne,hz⟩ := (alternatives_mem ..).mp hz
      obtain ⟨hs,hi,_,hr⟩ := (inter_iff ..).mp hz
      exact ⟨(maximal_chain_mem_iff ..).mpr ⟨ha,hb,hs,ra,rb,by simpa [rb] using hr,hab,hi⟩,
        (adjacent_iff ..).mpr (Or.inr (Or.inr ⟨rfl,rfl,ne⟩))⟩
  · rintro ⟨hm,hadj⟩
    rcases p with ⟨x,y,z⟩
    obtain ⟨hx,hy,hz,rx,ry,rz,hxy,hyz⟩ := (maximal_chain_mem_iff ..).mp hm
    rcases (adjacent_iff ..).mp hadj with ⟨ne,rfl,rfl⟩ | ⟨rfl,ne,rfl⟩ | ⟨rfl,rfl,ne⟩
    · apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨x,(alternatives_mem ..).mpr ⟨ne,(inter_iff ..).mpr
        ⟨hx,(included_iff 1 x bottom_subgroup).mpr (bottom_contained hx),hxy,by simpa [bottom_rank] using rx⟩⟩,rfl⟩
    · apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨y,(alternatives_mem ..).mpr ⟨ne,(inter_iff ..).mpr
        ⟨hy,hxy,hyz,by simpa [ra] using ry⟩⟩,rfl⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨z,(alternatives_mem ..).mpr ⟨ne,(inter_iff ..).mpr
        ⟨hz,hyz,(included_iff z 65535 hz).mpr (contained_top z),by simpa [rb] using rz⟩⟩,rfl⟩

theorem slots_count (a b c : Nat) (h : (a,b,c) ∈ maximalChains) :
    ((intermediates 1 b).erase a).length = 2 ∧
    ((intermediates a c).erase b).length = 2 ∧
    ((intermediates b 65535).erase c).length = 2 := by
  obtain ⟨ha,hb,hc,ra,rb,rc,hab,hbc⟩ := (maximal_chain_mem_iff a b c).mp h
  have hac := fun x hx => (included_iff b c hb).mp hbc x ((included_iff a b ha).mp hab x hx)
  have ha' := (inter_iff 1 b a).mpr
    ⟨ha,(included_iff 1 a bottom_subgroup).mpr (bottom_contained ha),hab,by simp [ra,bottom_rank]⟩
  have hb' := (inter_iff a c b).mpr ⟨hb,hab,hbc,by simp [ra,rb]⟩
  have hc' := (inter_iff b 65535 c).mpr
    ⟨hc,hbc,(included_iff c 65535 hc).mpr (contained_top c),by simp [rb,rc]⟩
  rw [List.length_erase_of_mem ha', List.length_erase_of_mem hb', List.length_erase_of_mem hc']
  rw [three_intermediate_bijection 1 b bottom_subgroup hb (bottom_contained hb) (by simp [rb,bottom_rank]),
    three_intermediate_bijection a c ha hc hac (by simp [ra,rc]),
    three_intermediate_bijection b 65535 hb top_subgroup (contained_top b) (by simp [top_rank,rb])]
  decide

theorem exactly_six_neighbors (p : Chain) (h : p ∈ maximalChains) :
    (maximalChains.filter (adjacent p)).length = 6 := by
  rcases p with ⟨a,b,c⟩
  have hp : (maximalChains.filter (adjacent (a,b,c))).Perm (slots a b c) :=
    (List.perm_ext_iff_of_nodup (FlagReplay.maximalChains_nodup.filter _) (slots_nodup a b c)).mpr
      (fun p => List.mem_filter.trans (slots_exact a b c h p).symm)
  rw [hp.length_eq]
  obtain ⟨h₁,h₂,h₃⟩ := slots_count a b c h
  simp [slots, h₁,h₂,h₃]
end SignalY.ExtensionIntervalAudit.FlagNeighbors

namespace SignalY.ExtensionIntervalAudit.RootDistance
open FlagReplay (rootShell rootShell_covers rootShell_sound)

private def earlier (n : Nat) : List Chain := (List.range n).flatMap rootShell

private theorem mem_earlier (i n : Nat) (c : Chain) (hi : i < n) (hc : c ∈ rootShell i) :
    c ∈ earlier n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hc⟩

-- A move preserves one of these pairs. Compare retained coordinates
-- only across shells that are too far apart, never rerun graph reachability.
private def sharesPair (x y : Chain) : Bool :=
  (x.1 == y.1 && x.2.1 == y.2.1) ||
  (x.1 == y.1 && x.2.2 == y.2.2) ||
  (x.2.1 == y.2.1 && x.2.2 == y.2.2)

private theorem adjacent_shares (x y : Chain) (h : adjacent x y = true) :
    sharesPair x y = true := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  rcases (FlagNeighbors.adjacent_iff ..).mp h with ⟨_,rfl,rfl⟩ | ⟨rfl,_,rfl⟩ | ⟨rfl,rfl,_⟩ <;>
    simp [sharesPair]

private def rowOK (j : Nat) : Bool :=
  (rootShell j).all (fun y => (earlier (j-1)).all (fun x => !(sharesPair x y)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem rows (j : Nat) (hj : j < 7) : rowOK j = true := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem step_bound (i j : Nat) (hj : j < 7) (x y : Chain)
    (hx : x ∈ rootShell i) (hy : y ∈ rootShell j) (ha : adjacent x y = true) :
    j ≤ i+1 := by
  by_cases h : j ≤ i+1
  · exact h
  have hm : x ∈ earlier (j-1) := mem_earlier _ _ _ (by omega) hx
  have he := List.all_eq_true.mp (List.all_eq_true.mp (rows j hj) y hy) x hm
  rw [adjacent_shares x y ha] at he
  contradiction

theorem no_shell_skip (i j : Nat) (hi : i < 7) (hj : j < 7) (x y : Chain)
    (hx : x ∈ rootShell i) (hy : y ∈ rootShell j) (ha : adjacent x y = true) :
    j ≤ i+1 ∧ i ≤ j+1 :=
  ⟨step_bound i j hj x y hx hy ha, step_bound j i hi y x hy hx
    ((adjacency_symmetric y x).trans ha)⟩

private theorem grow_bound (reached : List Chain) (b : Nat)
    (h : ∀ c ∈ reached, ∃ i ≤ b, c ∈ rootShell i) :
    ∀ c ∈ grow maximalChains reached, ∃ i ≤ b+1, c ∈ rootShell i := by
  intro c hc
  obtain ⟨hm,hg⟩ := List.mem_filter.mp hc
  rcases Bool.or_eq_true_iff.mp hg with hp | he
  · obtain ⟨i,hi,hs⟩ := h c (List.contains_iff_mem.mp hp)
    exact ⟨i,by omega,hs⟩
  · obtain ⟨p,hp,hadj⟩ := List.any_eq_true.mp he
    obtain ⟨i,hi,hs⟩ := h p hp
    obtain ⟨j,hj,hj'⟩ := rootShell_covers c hm
    have hh := step_bound i j hj p c hs hj' hadj
    exact ⟨j,by omega,hj'⟩

theorem reach_bound (k b : Nat) (reached : List Chain)
    (h : ∀ c ∈ reached, ∃ i ≤ b, c ∈ rootShell i) :
    ∀ c ∈ reach maximalChains k reached, ∃ i ≤ b+k, c ∈ rootShell i := by
  induction k generalizing b reached with
  | zero => simpa [reach] using h
  | succ k ih =>
    intro c hc
    obtain ⟨i,hi,hs⟩ := ih (b+1) _ (grow_bound _ _ h) c hc
    exact ⟨i,by omega,hs⟩

def sixthWitness : Chain := (257,4369,21845)

set_option maxRecDepth 8192 in
private theorem sixthWitness_not_earlier : !((earlier 6).contains sixthWitness) = true := by decide

theorem sixthWitness_requires_six :
    sixthWitness ∈ rootShell 6 ∧
      ∀ n < 6, sixthWitness ∉ reach maximalChains n [rootChain] := by
  refine ⟨List.mem_cons_self, ?_⟩
  intro n hn hmem
  obtain ⟨i,hi,hm⟩ := reach_bound n 0 [rootChain]
    (fun c hc => ⟨0,Nat.le_refl _,hc⟩) sixthWitness hmem
  have h := List.contains_iff_mem.mpr (mem_earlier i 6 _ (by omega) hm)
  have he := sixthWitness_not_earlier
  rw [h] at he
  contradiction
theorem sixthWitness_exact :
    sixthWitness ∈ reach maximalChains 6 [rootChain] ∧
      ∀ n < 6, sixthWitness ∉ reach maximalChains n [rootChain] :=
  ⟨(rootShell_sound 6 (by decide) _ sixthWitness_requires_six.1).2, sixthWitness_requires_six.2⟩
end SignalY.ExtensionIntervalAudit.RootDistance

namespace SignalY.ExtensionIntervalAudit.FlagMask

attribute [local irreducible] maximalChains subgroups

/-- Read a reached flag by its unchanged position in the original carrier. -/
def Represents (mask : Nat) (reached : List Chain) : Prop :=
  ∀ j, j < chainArray.size → (mask.testBit j = true ↔ chainArray[j]! ∈ reached)

private theorem fold_bit (indices : List Nat) (emit : Nat → Nat) (j seed : Nat) :
    (indices.foldl (fun acc i => acc ||| emit i) seed).testBit j = true ↔
      seed.testBit j = true ∨ ∃ i ∈ indices, (emit i).testBit j = true := by
  induction indices generalizing seed with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true_iff, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨k,hk,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i,Or.inl rfl,h⟩
      · exact Or.inr ⟨k,Or.inr hk,h⟩
    · rintro (h | ⟨k,rfl | hk,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨k,hk,h⟩

private theorem guarded_fold_bit (indices : List Nat) (guard : Nat → Bool)
    (emit : Nat → Nat) (j seed : Nat) :
    (indices.foldl (fun acc i => if guard i then acc ||| emit i else acc) seed).testBit j = true ↔
      seed.testBit j = true ∨ ∃ i ∈ indices, guard i = true ∧ (emit i).testBit j = true := by
  have hf : (fun acc i => if guard i then acc ||| emit i else acc) =
      (fun acc i => acc ||| (if guard i then emit i else 0)) := by
    funext acc i
    cases guard i <;> simp
  rw [hf, fold_bit]
  constructor
  · rintro (h | ⟨i,hi,h⟩)
    · exact Or.inl h
    · cases e : guard i with
      | false => simp [e] at h
      | true => exact Or.inr ⟨i,hi,e,by simpa [e] using h⟩
  · rintro (h | ⟨i,hi,hg,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,hi,by simpa [hg] using h⟩

private theorem singleton_bit (i j : Nat) :
    ((1 : Nat) <<< i).testBit j = true ↔ i = j := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem chain_at (j : Nat) (hj : j < chainArray.size) :
    chainArray[j]! ∈ maximalChains := by
  have h : j < maximalChains.length := by simpa [chainArray] using hj
  exact List.mem_iff_getElem.mpr ⟨j,h,by simp [getElem!_pos, chainArray, h]⟩

theorem chain_index (c : Chain) (hc : c ∈ maximalChains) :
    ∃ j < chainArray.size, chainArray[j]! = c := by
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp hc
  exact ⟨j,by simpa [chainArray] using hj,by simpa [getElem!_pos, chainArray, hj] using h⟩

private theorem chain_index_inj (i j : Nat) (hi : i < chainArray.size) (hj : j < chainArray.size)
    (h : chainArray[i]! = chainArray[j]!) : i = j := by
  have hi' : i < maximalChains.length := by simpa [chainArray] using hi
  have hj' : j < maximalChains.length := by simpa [chainArray] using hj
  apply FlagReplay.maximalChains_nodup.eq_of_getElem_eq hi' hj'
  simpa [getElem!_pos, chainArray, hi', hj'] using h

theorem neighbor_bit (i j : Nat) (hi : i < chainArray.size) :
    neighborMasks[i]!.testBit j = true ↔ j < chainArray.size ∧ adjacent chainArray[i]! chainArray[j]! = true := by
  have hi' : i < neighborMasks.size := by simpa [neighborMasks] using hi
  let row := fun c : Chain => (List.range chainArray.size).foldl (fun acc k =>
    if adjacent c chainArray[k]! then acc ||| (1 <<< k) else acc) 0
  have e : neighborMasks[i]! = row chainArray[i]! :=
    (getElem!_pos neighborMasks i hi').trans
      ((Array.getElem_map row (xs := chainArray) (i := i) hi').trans (congrArg row (getElem!_pos chainArray i hi).symm))
  rw [e]
  change ((List.range chainArray.size).foldl (fun acc k =>
    if adjacent chainArray[i]! chainArray[k]! then acc ||| (1 <<< k) else acc) 0).testBit j = true ↔ _
  rw [guarded_fold_bit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨k,hk,ha,hb⟩
    have e := (singleton_bit k j).mp hb
    subst k
    exact ⟨List.mem_range.mp hk,ha⟩
  · rintro ⟨hj,ha⟩
    exact ⟨j,List.mem_range.mpr hj,ha,(singleton_bit j j).mpr rfl⟩

theorem step_bit (mask j : Nat) :
    (reachMaskStep neighborMasks mask).testBit j = true ↔ mask.testBit j = true ∨
      ∃ i < chainArray.size, mask.testBit i = true ∧
        j < chainArray.size ∧ adjacent chainArray[i]! chainArray[j]! = true := by
  rw [reachMaskStep, guarded_fold_bit]
  have h : neighborMasks.size = chainArray.size := by simp [neighborMasks]
  rw [h]
  constructor
  · rintro (hj | ⟨i,hi,hm,hn⟩)
    · exact Or.inl hj
    · have hi' := List.mem_range.mp hi
      exact Or.inr ⟨i,hi',hm,(neighbor_bit i j hi').mp hn⟩
  · rintro (hj | ⟨i,hi,hm,hn⟩)
    · exact Or.inl hj
    · exact Or.inr ⟨i,List.mem_range.mpr hi,hm,(neighbor_bit i j hi).mpr hn⟩

theorem singleton_represents (i : Nat) (hi : i < chainArray.size) :
    Represents (1 <<< i) [chainArray[i]!] := by
  intro j hj
  rw [singleton_bit, List.mem_singleton]
  exact ⟨fun e => e ▸ rfl,fun e => chain_index_inj i j hi hj e.symm⟩

theorem step_represents (mask : Nat) (reached : List Chain)
    (hr : ∀ c ∈ reached, c ∈ maximalChains) (hm : Represents mask reached) :
    Represents (reachMaskStep neighborMasks mask) (grow maximalChains reached) := by
  intro j hj
  apply (step_bit mask j).trans
  let p := fun c : Chain => reached.contains c || reached.any (fun d => adjacent d c)
  have hg : chainArray[j]! ∈ grow maximalChains reached ↔
      chainArray[j]! ∈ maximalChains ∧ p chainArray[j]! = true :=
    List.mem_filter
  refine Iff.trans ?_ hg.symm
  constructor
  · intro h
    refine ⟨chain_at j hj, Bool.or_eq_true_iff.mpr ?_⟩
    rcases h with h | ⟨i,hi,hb,_,ha⟩
    · exact Or.inl (List.contains_iff_mem.mpr ((hm j hj).mp h))
    · exact Or.inr (List.any_eq_true.mpr ⟨_,(hm i hi).mp hb,ha⟩)
  · rintro ⟨_,h⟩
    change (reached.contains chainArray[j]! ||
      reached.any (fun d => adjacent d chainArray[j]!)) = true at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Or.inl ((hm j hj).mpr (List.contains_iff_mem.mp h))
    · obtain ⟨c,hc,ha⟩ := List.any_eq_true.mp h
      obtain ⟨i,hi,e⟩ := chain_index c (hr c hc)
      exact Or.inr ⟨i,hi,(hm i hi).mpr (e.symm ▸ hc),hj,e.symm ▸ ha⟩

private theorem grow_in_carrier (reached : List Chain) (c : Chain)
    (hc : c ∈ grow maximalChains reached) : c ∈ maximalChains :=
  (List.mem_filter.mp hc).1

private theorem transfer_iterations {A B : Type} (runA : Nat → A → A) (runB : Nat → B → B)
    (f : A → A) (g : B → B) (R : A → B → Prop) (valid : B → Prop)
    (az : ∀ a, runA 0 a = a) (bz : ∀ b, runB 0 b = b)
    (as : ∀ n a, runA (n+1) a = runA n (f a))
    (bs : ∀ n b, runB (n+1) b = runB n (g b))
    (vg : ∀ b, valid (g b)) (step : ∀ a b, valid b → R a b → R (f a) (g b))
    (n : Nat) (a : A) (b : B) (hv : valid b) (hr : R a b) : R (runA n a) (runB n b) := by
  induction n generalizing a b with
  | zero => rw [az,bz]; exact hr
  | succ n ih =>
    rw [as,bs]
    exact ih (f a) (g b) (vg b) (step a b hv hr)

theorem reach_represents (k mask : Nat) (reached : List Chain)
    (hr : ∀ c ∈ reached, c ∈ maximalChains) (hm : Represents mask reached) :
    Represents (reachMask neighborMasks k mask) (reach maximalChains k reached) :=
  transfer_iterations (reachMask neighborMasks) (reach maximalChains)
    (reachMaskStep neighborMasks) (grow maximalChains) Represents
    (fun l => ∀ c ∈ l, c ∈ maximalChains)
    (reachMask.eq_1 neighborMasks) (reach.eq_1 maximalChains)
    (fun n a => reachMask.eq_2 neighborMasks a n) (fun n b => reach.eq_2 maximalChains b n)
    grow_in_carrier step_represents k mask reached hr hm

theorem reach_from_index (k i j : Nat) (hi : i < chainArray.size) (hj : j < chainArray.size) :
    (reachMask neighborMasks k (1 <<< i)).testBit j = true ↔
      chainArray[j]! ∈ reach maximalChains k [chainArray[i]!] :=
  reach_represents k _ _
    (fun _ hc => (List.mem_singleton.mp hc).symm ▸ chain_at i hi)
    (singleton_represents i hi) j hj

end SignalY.ExtensionIntervalAudit.FlagMask

namespace SignalY.ExtensionIntervalAudit.FlagMask

theorem carrier_size : chainArray.size = 315 :=
  (List.size_toArray (as := maximalChains)).trans maximal_chain_count

theorem full_bit (j : Nat) (hj : j < chainArray.size) : fullMask.testBit j = true :=
  (Nat.testBit_two_pow_sub_one 315 j).trans (decide_eq_true (carrier_size ▸ hj))

private theorem far_index : ∃ j < chainArray.size, chainArray[j]! = RootDistance.sixthWitness :=
  chain_index _ (FlagReplay.rootShell_sound 6 (by decide) _ RootDistance.sixthWitness_requires_six.1).1

private theorem absent_bit (i j : Nat) (hi : i < chainArray.size) (hj : j < chainArray.size)
    (ei : chainArray[i]! = rootChain) (ej : chainArray[j]! = RootDistance.sixthWitness) :
    ¬ (reachMask neighborMasks 5 (1 <<< i)).testBit j = true := by
  intro hb
  have hmem := (reach_from_index 5 i j hi hj).mp hb
  have hmem' : RootDistance.sixthWitness ∈ reach maximalChains 5 [rootChain] :=
    by simpa only [ei,ej] using hmem
  exact RootDistance.sixthWitness_exact.2 5 (by decide) hmem'

private theorem bit_gap (a b j : Nat) (ha : ¬ a.testBit j = true) (hb : b.testBit j = true) :
    a ≠ b := fun h => ha ((congrArg (fun m : Nat => m.testBit j) h).trans hb)

theorem lower_witness : ∃ i < chainArray.size, reachMask neighborMasks 5 (1 <<< i) ≠ fullMask := by
  obtain ⟨i,hi,ei⟩ := chain_index rootChain (List.contains_iff_mem.mp root_valid)
  obtain ⟨j,hj,ej⟩ := far_index
  exact ⟨i,hi,bit_gap _ _ j (absent_bit i j hi hj ei ej) (full_bit j hj)⟩

theorem lower_six_bool :
    (List.range chainArray.size).any
      (fun i => reachMask neighborMasks 5 (1 <<< i) != fullMask) = true := by
  obtain ⟨i,hi,h⟩ := lower_witness
  exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,bne_iff_ne.mpr h⟩

end SignalY.ExtensionIntervalAudit.FlagMask

namespace SignalY.ExtensionIntervalAudit

theorem distance_lower_six :
    (List.range chainArray.size).any
      (fun i => reachMask neighborMasks 5 (1 <<< i) != fullMask) = true :=
  FlagMask.lower_six_bool

#print axioms distance_lower_six
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit.FlagTransport

/-- A relabeling preserves the flag carrier and every one-rank move. -/
structure Relabeling where
  send : Chain → Chain
  valid : ∀ x ∈ maximalChains, send x ∈ maximalChains
  injectiveOn : ∀ x ∈ maximalChains, ∀ y ∈ maximalChains, send x = send y → x = y
  preserves : ∀ x ∈ maximalChains, ∀ y ∈ maximalChains,
    adjacent (send x) (send y) = adjacent x y

private theorem map_nodup (e : Relabeling) : (maximalChains.map e.send).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_forall_sublist.mpr
  intro a b hsub he
  have h₁ := hsub.subset (by simp : a ∈ [a,b])
  have h₂ := hsub.subset (by simp : b ∈ [a,b])
  have hn := List.pairwise_iff_forall_sublist.mp FlagReplay.maximalChains_nodup hsub
  exact hn (e.injectiveOn a h₁ b h₂ he)

theorem preimage (e : Relabeling) (y : Chain) (hy : y ∈ maximalChains) :
    ∃ x ∈ maximalChains, e.send x = y := by
  have hcover := FlagReplay.equal_length_cover (map_nodup e)
    (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact e.valid x hx)
    FlagReplay.maximalChains_nodup (List.length_map e.send)
  exact List.mem_map.mp (hcover y hy)

private theorem grow_transport (e : Relabeling) (seen image : List Chain)
    (hv : ∀ z ∈ seen, z ∈ maximalChains) (ht : ∀ z ∈ seen, e.send z ∈ image) :
    ∀ z ∈ grow maximalChains seen, e.send z ∈ grow maximalChains image := by
  intro z hz
  have h := List.mem_filter.mp hz
  refine List.mem_filter.mpr ⟨e.valid z h.1, Bool.or_eq_true_iff.mpr ?_⟩
  rcases Bool.or_eq_true_iff.mp h.2 with hp | hp
  · exact Or.inl (List.contains_iff_mem.mpr (ht z (List.contains_iff_mem.mp hp)))
  · obtain ⟨p,hp,he⟩ := List.any_eq_true.mp hp
    exact Or.inr (List.any_eq_true.mpr ⟨e.send p,ht p hp,
      (e.preserves p (hv p hp) z h.1).trans he⟩)

theorem reach_transport (e : Relabeling) (n : Nat) (seen image : List Chain)
    (hv : ∀ z ∈ seen, z ∈ maximalChains) (ht : ∀ z ∈ seen, e.send z ∈ image) :
    ∀ z ∈ reach maximalChains n seen, e.send z ∈ reach maximalChains n image := by
  induction n generalizing seen image with
  | zero => simpa only [reach.eq_1] using ht
  | succ n ih =>
    simp only [reach.eq_2]
    exact ih _ _ (fun _ h => (List.mem_filter.mp h).1) (grow_transport e seen image hv ht)

theorem root_transport (e : Relabeling) (t : Chain) (ht : t ∈ maximalChains) :
    t ∈ reach maximalChains 6 [e.send rootChain] := by
  obtain ⟨x,hx,h⟩ := preimage e t ht
  have hv : ∀ z ∈ [rootChain], z ∈ maximalChains :=
    fun _ hz => (List.mem_singleton.mp hz).symm ▸ (List.contains_iff_mem.mp root_valid)
  have hi : ∀ z ∈ [rootChain], e.send z ∈ [e.send rootChain] :=
    fun _ hz => (List.mem_singleton.mp hz).symm ▸ List.mem_singleton_self _
  exact h ▸ reach_transport e 6 [rootChain] [e.send rootChain] hv hi x
    (FlagReplay.root_replay_complete x hx)

/-- The remaining upper-bound obligation is a relabeling sending the root to each source. -/
theorem all_pairs_of_root_orbit
    (orbit : ∀ s ∈ maximalChains, ∃ e : Relabeling, e.send rootChain = s) :
    ∀ s ∈ maximalChains, ∀ t ∈ maximalChains, t ∈ reach maximalChains 6 [s] := by
  intro s hs t ht
  obtain ⟨e,h⟩ := orbit s hs
  exact h ▸ root_transport e t ht

/-- Apply one subgroup relabeling to the retained rank positions, without changing their order. -/
def onRanks (f : Nat → Nat) (c : Chain) : Chain :=
  (f c.1,f c.2.1,f c.2.2)

private theorem rank_fields (x : Chain) (hx : x ∈ maximalChains) :
    x.1 ∈ subgroups ∧ x.2.1 ∈ subgroups ∧ x.2.2 ∈ subgroups := by
  rcases x with ⟨a,b,c⟩
  obtain ⟨ha,hb,hc,_⟩ := (maximal_chain_mem_iff a b c).mp hx
  exact ⟨ha,hb,hc⟩

def fromRanks (f : Nat → Nat)
    (moves : ∀ x ∈ maximalChains, onRanks f x ∈ maximalChains)
    (inj : ∀ a ∈ subgroups, ∀ b ∈ subgroups, f a = f b → a = b) : Relabeling where
  send := onRanks f
  valid := moves
  injectiveOn := by
    intro x hx y hy h
    obtain ⟨a,b,c⟩ := rank_fields x hx
    obtain ⟨d,e,g⟩ := rank_fields y hy
    have h₁ := inj _ a _ d (congrArg (fun p : Chain => p.1) h)
    have h₂ := inj _ b _ e (congrArg (fun p : Chain => p.2.1) h)
    have h₃ := inj _ c _ g (congrArg (fun p : Chain => p.2.2) h)
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  preserves := by
    intro x hx y hy
    obtain ⟨a,b,c⟩ := rank_fields x hx
    obtain ⟨d,e,g⟩ := rank_fields y hy
    have bit (u : Nat) (hu : u ∈ subgroups) (v : Nat) (hv : v ∈ subgroups) :
        (f u == f v) = (u == v) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨inj u hu v hv,congrArg f⟩
    simp only [adjacent, onRanks, bit _ a _ d, bit _ b _ e, bit _ c _ g]

end SignalY.ExtensionIntervalAudit.FlagTransport

namespace SignalY.ExtensionIntervalAudit.FlagMask

/-- A single growth step does not create bits for nonexistent flag indices. -/
theorem step_outside (mask j : Nat) (hj : ¬ j < chainArray.size) :
    (reachMaskStep neighborMasks mask).testBit j = mask.testBit j := by
  apply Bool.eq_iff_iff.mpr
  rw [step_bit]
  constructor
  · rintro (h | ⟨_,_,_,h,_⟩)
    · exact h
    · exact False.elim (hj h)
  · exact Or.inl

theorem reach_outside (k mask j : Nat) (hj : ¬ j < chainArray.size) :
    (reachMask neighborMasks k mask).testBit j = mask.testBit j := by
  induction k generalizing mask with
  | zero => rw [reachMask.eq_1]
  | succ k ih =>
    rw [reachMask.eq_2]
    exact (ih _).trans (step_outside mask j hj)

theorem full_mask_of_carrier
    (s : Nat) (hs : s < chainArray.size)
    (h : ∀ t ∈ maximalChains, t ∈ reach maximalChains 6 [chainArray[s]!]) :
    reachMask neighborMasks 6 (1 <<< s) = fullMask := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < chainArray.size
  · have ht := (reach_from_index 6 s j hs hj).mpr (h _ (chain_at j hj))
    exact ht.trans (full_bit j hj).symm
  · have hfalse : ((1 : Nat) <<< s).testBit j = false := by
      cases bit : ((1 : Nat) <<< s).testBit j
      · rfl
      · have e := (singleton_bit s j).mp bit
        exact False.elim (hj (e ▸ hs))
    have hfull : fullMask.testBit j = false := by
      have hn : ¬ j < 315 := fun h => hj (carrier_size.symm ▸ h)
      exact (Nat.testBit_two_pow_sub_one 315 j).trans (decide_eq_false hn)
    exact (reach_outside 6 (1 <<< s) j hj).trans (hfalse.trans hfull.symm)

end SignalY.ExtensionIntervalAudit.FlagMask

namespace SignalY.ExtensionIntervalAudit.FlagTransport

theorem upper_mask_of_root_orbit
    (orbit : ∀ s ∈ maximalChains, ∃ e : Relabeling, e.send rootChain = s) :
    (List.range chainArray.size).all
      (fun i => reachMask neighborMasks 6 (1 <<< i) == fullMask) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hs := List.mem_range.mp hi
  apply beq_iff_eq.mpr
  exact FlagMask.full_mask_of_carrier i hs
    (all_pairs_of_root_orbit orbit _ (FlagMask.chain_at i hs))

end SignalY.ExtensionIntervalAudit.FlagTransport

namespace SignalY.ExtensionIntervalAudit.FlagTransport
open BinaryDimension IntervalOrbit

/-- A checked linear change of the sixteen vector codes. -/
structure LinearCodes where
  send : Nat → Nat
  zero : send 0 = 0
  width : ∀ x < 16, send x < 16
  inj : ∀ x < 16, ∀ y < 16, send x = send y → x = y
  add : ∀ x < 16, ∀ y < 16, send (x ^^^ y) = send x ^^^ send y

def imageMask (f : Nat → Nat) (s : Nat) : Nat :=
  (members s).foldl (fun a x => a ||| (1 <<< f x)) 0

private theorem image_bit (f : Nat → Nat) (s y : Nat) :
    (imageMask f s).testBit y = true ↔ ∃ x ∈ members s, f x = y := by
  unfold imageMask
  rw [FlagMask.fold_bit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, FlagMask.singleton_bit]

private theorem image_member (f : LinearCodes) (s y : Nat) :
    y ∈ members (imageMask f.send s) ↔ ∃ x ∈ members s, f.send x = y := by
  constructor
  · exact fun h => (image_bit ..).mp (member_bit h)
  · rintro ⟨x,hx,rfl⟩
    exact mem_of_bit (f.width x (member_width hx)) ((image_bit ..).mpr ⟨x,hx,rfl⟩)

private theorem image_width (f : LinearCodes) (s : Nat) : imageMask f.send s < 65536 := by
  change imageMask f.send s < 2^16
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h : (imageMask f.send s).testBit i
  · rfl
  · obtain ⟨x,hx,e⟩ := (image_bit ..).mp h
    exact False.elim (Nat.not_lt_of_ge hi (e ▸ f.width x (member_width hx)))

theorem image_subgroup (f : LinearCodes) (s : Nat) (hs : s ∈ subgroups) :
    imageMask f.send s ∈ subgroups := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (image_width f s),Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · exact (image_bit ..).mpr ⟨0,zero_mem hs,f.zero⟩
  · apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨u,hu,rfl⟩ := (image_member ..).mp hx
    obtain ⟨v,hv,rfl⟩ := (image_member ..).mp hy
    exact (image_bit ..).mpr ⟨u ^^^ v,add_mem hs hu hv,
      f.add u (member_width hu) v (member_width hv)⟩

private theorem image_map_nodup (f : LinearCodes) (s : Nat) : ((members s).map f.send).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_forall_sublist.mpr
  intro u v h he
  have hu : u ∈ members s := h.subset (by simp)
  have hv : v ∈ members s := h.subset (by simp)
  exact (List.pairwise_iff_forall_sublist.mp (members_nodup s) h)
    (f.inj u (member_width hu) v (member_width hv) he)

theorem image_rank (f : LinearCodes) (s : Nat) :
    dimension (imageMask f.send s) = dimension s := by
  have hp : (members (imageMask f.send s)).Perm ((members s).map f.send) :=
    (List.perm_ext_iff_of_nodup (members_nodup _) (image_map_nodup f s)).mpr
      (fun x => (image_member f s x).trans List.mem_map.symm)
  unfold dimension
  rw [hp.length_eq,List.length_map]

private theorem image_included (f : LinearCodes) (s t : Nat) (hs : s ∈ subgroups)
    (h : included s t = true) : included (imageMask f.send s) (imageMask f.send t) = true := by
  apply (included_iff _ _ (image_subgroup f s hs)).mpr
  intro x hx
  obtain ⟨u,hu,e⟩ := (image_member ..).mp hx
  exact (image_member ..).mpr ⟨u,(included_iff s t hs).mp h u hu,e⟩

private theorem bits_below (s j : Nat) (hs : s ∈ subgroups) (h : s.testBit j = true) : j < 16 := by
  by_cases hj : j < 16
  · exact hj
  · have hb : s < 2^16 := List.mem_range.mp (List.mem_filter.mp hs).1
    have hp : 2^16 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    exact False.elim (Bool.false_ne_true ((Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hp)).symm.trans h))

private theorem image_inj (f : LinearCodes) (s : Nat) (hs : s ∈ subgroups)
    (t : Nat) (ht : t ∈ subgroups) (he : imageMask f.send s = imageMask f.send t) : s = t := by
  have pull : ∀ a b x, imageMask f.send a = imageMask f.send b → x ∈ members a → x ∈ members b := by
    intro a b x e hx
    have hi : f.send x ∈ members (imageMask f.send a) := (image_member ..).mpr ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := (image_member f b _).mp (e ▸ hi)
    have eq := f.inj y (member_width hy) x (member_width hx) hxy
    exact eq ▸ hy
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => member_bit (pull s t j he (mem_of_bit (bits_below s j hs h) h)),
    fun h => member_bit (pull t s j he.symm (mem_of_bit (bits_below t j ht h) h))⟩

def linearRelabeling (f : LinearCodes) : Relabeling :=
  fromRanks (imageMask f.send) (by
    intro x hx
    rcases x with ⟨a,b,c⟩
    obtain ⟨ha,hb,hc,ra,rb,rc,hab,hbc⟩ := (maximal_chain_mem_iff a b c).mp hx
    exact (maximal_chain_mem_iff ..).mpr
      ⟨image_subgroup f a ha,image_subgroup f b hb,image_subgroup f c hc,
        (image_rank f a).trans ra,(image_rank f b).trans rb,(image_rank f c).trans rc,
        image_included f a b ha hab,image_included f b c hb hbc⟩) (image_inj f)

-- Exchange two adjacent basis vectors, optionally adding the first to its image.
private def elementary (i : Nat) (mix : Bool) (x : Nat) : Nat :=
  let a : Nat := 1 <<< i
  let b : Nat := 1 <<< (i+1)
  x ^^^ (if x.testBit i then (if mix then b else a ^^^ b) else 0) ^^^
    (if x.testBit (i+1) then a ^^^ b else 0)

private def six : List (Nat × Bool) :=
  [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

private def codesOK (f : Nat → Nat) : Bool :=
  f 0 == 0 && vectors.all (fun x => decide (f x < 16)) &&
    vectors.all (fun x => vectors.all (fun y =>
      ((f x == f y) == (x == y)) && (f (x ^^^ y) == (f x ^^^ f y))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
private theorem six_codes : six.all (fun k => codesOK (elementary k.1 k.2)) = true := by decide

private def ofCheck (f : Nat → Nat) (h : codesOK f = true) : LinearCodes := by
  have hh := Bool.and_eq_true_iff.mp h
  have hz := (Bool.and_eq_true_iff.mp hh.1).1
  have hw := (Bool.and_eq_true_iff.mp hh.1).2
  have hp := hh.2
  have pair (x : Nat) (hx : x < 16) (y : Nat) (hy : y < 16) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hp x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy))
  exact ⟨f,beq_iff_eq.mp hz,
    fun x hx => of_decide_eq_true (List.all_eq_true.mp hw x (List.mem_range.mpr hx)),
    fun x hx y hy hxy => by
      have eq := beq_iff_eq.mp (pair x hx y hy).1
      exact beq_iff_eq.mp (eq.symm.trans (beq_iff_eq.mpr hxy)),
    fun x hx y hy => beq_iff_eq.mp (pair x hx y hy).2⟩

private def stepRelabeling (k : Nat × Bool) (hk : k ∈ six) : Relabeling :=
  linearRelabeling (ofCheck _ (List.all_eq_true.mp six_codes k hk))

private def rootImages : List Chain :=
  six.map (fun k => onRanks (imageMask (elementary k.1 k.2)) rootChain)

private theorem images_unique : rootImages.Nodup := by decide
private theorem images_edges : rootImages.all (adjacent rootChain) = true := by decide

theorem root_neighbors_linear (t : Chain) (ht : t ∈ maximalChains)
    (ha : adjacent rootChain t = true) : ∃ f : LinearCodes, (linearRelabeling f).send rootChain = t := by
  have hl : rootImages.length = (maximalChains.filter (adjacent rootChain)).length :=
    (show rootImages.length = 6 by decide).trans
      (FlagNeighbors.exactly_six_neighbors rootChain root_member).symm
  have hs : ∀ y ∈ rootImages, y ∈ maximalChains.filter (adjacent rootChain) := by
    intro y hy
    have he := List.all_eq_true.mp images_edges y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    exact List.mem_filter.mpr ⟨(stepRelabeling k hk).valid rootChain root_member,he⟩
  have hm := FlagReplay.equal_length_cover images_unique hs
    (FlagReplay.maximalChains_nodup.filter _) hl t (List.mem_filter.mpr ⟨ht,ha⟩)
  obtain ⟨k,hk,he⟩ := List.mem_map.mp hm
  exact ⟨ofCheck _ (List.all_eq_true.mp six_codes k hk),he⟩

theorem root_neighbors_relabel (t : Chain) (ht : t ∈ maximalChains)
    (ha : adjacent rootChain t = true) : ∃ e : Relabeling, e.send rootChain = t := by
  obtain ⟨f,hf⟩ := root_neighbors_linear t ht ha
  exact ⟨linearRelabeling f,hf⟩

private def identity : Relabeling :=
  ⟨id, fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ => rfl⟩

private def compose (outer inner : Relabeling) : Relabeling :=
  ⟨fun x => outer.send (inner.send x),
    fun x hx => outer.valid _ (inner.valid x hx),
    fun x hx y hy h => inner.injectiveOn x hx y hy
      (outer.injectiveOn _ (inner.valid x hx) _ (inner.valid y hy) h),
    fun x hx y hy => (outer.preserves _ (inner.valid x hx) _ (inner.valid y hy)).trans
      (inner.preserves x hx y hy)⟩

private theorem extend_orbit (x y : Chain) (hy : y ∈ maximalChains)
    (h : adjacent x y = true) (he : ∃ e : Relabeling, e.send rootChain = x) :
    ∃ e : Relabeling, e.send rootChain = y := by
  obtain ⟨e,ex⟩ := he
  obtain ⟨u,hu,eu⟩ := preimage e y hy
  have h' : adjacent (e.send rootChain) (e.send u) = true :=
    (congrArg (fun z => adjacent z (e.send u)) ex).trans
      ((congrArg (adjacent x) eu).trans h)
  have ha := (e.preserves rootChain root_member u hu).symm.trans h'
  obtain ⟨g,hg⟩ := root_neighbors_relabel u hu ha
  exact ⟨compose e g,(congrArg e.send hg).trans eu⟩

private theorem orbit_grow (seen : List Chain)
    (hr : ∀ t ∈ seen, ∃ e : Relabeling, e.send rootChain = t) :
    ∀ t ∈ grow maximalChains seen, ∃ e : Relabeling, e.send rootChain = t := by
  intro t ht
  obtain ⟨hv,h⟩ := List.mem_filter.mp ht
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact hr t (List.contains_iff_mem.mp h)
  · obtain ⟨p,hp,ha⟩ := List.any_eq_true.mp h
    exact extend_orbit p t hv ha (hr p hp)

private theorem orbit_reach (n : Nat) (seen : List Chain)
    (hr : ∀ t ∈ seen, ∃ e : Relabeling, e.send rootChain = t) :
    ∀ t ∈ reach maximalChains n seen, ∃ e : Relabeling, e.send rootChain = t := by
  induction n generalizing seen with
  | zero => simpa only [reach.eq_1] using hr
  | succ n ih =>
    simp only [reach.eq_2]
    exact ih _ (orbit_grow seen hr)

theorem root_orbit_covers (t : Chain) (ht : t ∈ maximalChains) :
    ∃ e : Relabeling, e.send rootChain = t :=
  orbit_reach 6 [rootChain] (fun _ h => ⟨identity,(List.mem_singleton.mp h).symm⟩)
    t (FlagReplay.root_replay_complete t ht)

/-- Linear image preserves exact intersection, not only flag adjacency. -/
theorem image_meet (f : LinearCodes) (s t : Nat) :
    imageMask f.send (s &&& t) = imageMask f.send s &&& imageMask f.send t := by
  have hm (x : Nat) : x ∈ members (s &&& t) ↔ x ∈ members s ∧ x ∈ members t := by
    constructor
    · intro h
      have hb := Bool.and_eq_true_iff.mp (Nat.testBit_and .. ▸ member_bit h)
      exact ⟨mem_of_bit (member_width h) hb.1,mem_of_bit (member_width h) hb.2⟩
    · rintro ⟨hs,ht⟩
      exact mem_of_bit (member_width hs) (by rw [Nat.testBit_and,member_bit hs,member_bit ht]; rfl)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true_iff, image_bit, image_bit, image_bit]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,((hm x).mp hx).1,rfl⟩,⟨x,((hm x).mp hx).2,rfl⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    have e := f.inj x (member_width hx) y (member_width hy) (ex.trans ey.symm)
    exact ⟨x,(hm x).mpr ⟨hx,e.symm ▸ hy⟩,ex⟩

theorem image_bottom (f : LinearCodes) : imageMask f.send 1 = 1 := by
  have h : members 1 = [0] := by decide
  simp [imageMask, h, f.zero]

theorem image_top (f : LinearCodes) : imageMask f.send 65535 = 65535 := by
  have hlen : (members (imageMask f.send 65535)).length = 16 := by
    have hp := (List.perm_ext_iff_of_nodup (members_nodup _) (image_map_nodup f 65535)).mpr
      (fun x => (image_member f 65535 x).trans List.mem_map.symm)
    rw [hp.length_eq,List.length_map]
    decide
  apply equal_of_contained_size _ _ (image_subgroup f _ top_subgroup) top_subgroup
  · exact contained_top _
  · rw [hlen]; decide

private def linearIdentity : LinearCodes :=
  ⟨id,rfl,fun _ h => h,fun _ _ _ _ h => h,fun _ _ _ _ => rfl⟩

private def linearCompose (f g : LinearCodes) : LinearCodes :=
  ⟨fun x => f.send (g.send x), by rw [g.zero,f.zero],
    fun x hx => f.width _ (g.width x hx),
    fun x hx y hy h => g.inj x hx y hy (f.inj _ (g.width x hx) _ (g.width y hy) h),
    fun x hx y hy => by rw [g.add x hx y hy,f.add _ (g.width x hx) _ (g.width y hy)]⟩

private theorem image_id (s : Nat) (hs : s ∈ subgroups) :
    imageMask linearIdentity.send s = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, image_bit]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact member_bit hx
  · intro h
    exact ⟨i,mem_of_bit (bits_below s i hs h) h,rfl⟩

private theorem image_comp (f g : LinearCodes) (s : Nat) :
    imageMask (linearCompose f g).send s = imageMask f.send (imageMask g.send s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, image_bit, image_bit]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨g.send x,(image_member ..).mpr ⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (image_member ..).mp hy
    exact ⟨x,hx,rfl⟩

private theorem linear_extend (x y : Chain) (hy : y ∈ maximalChains)
    (h : adjacent x y = true) (he : ∃ f : LinearCodes, (linearRelabeling f).send rootChain = x) :
    ∃ f : LinearCodes, (linearRelabeling f).send rootChain = y := by
  obtain ⟨f,ex⟩ := he
  let e := linearRelabeling f
  obtain ⟨u,hu,eu⟩ := preimage e y hy
  have ha : adjacent rootChain u = true := by
    rw [← e.preserves rootChain root_member u hu, ex, eu]
    exact h
  obtain ⟨g,hg⟩ := root_neighbors_linear u hu ha
  refine ⟨linearCompose f g, ?_⟩
  have hcomp : (linearRelabeling (linearCompose f g)).send rootChain =
      e.send ((linearRelabeling g).send rootChain) := by
    change onRanks (imageMask (linearCompose f g).send) rootChain =
      onRanks (imageMask f.send) (onRanks (imageMask g.send) rootChain)
    simp only [onRanks,image_comp]
  exact hcomp.trans ((congrArg e.send hg).trans eu)

theorem root_linear_orbit (t : Chain) (ht : t ∈ maximalChains) :
    ∃ f : LinearCodes, (linearRelabeling f).send rootChain = t := by
  have hi : (linearRelabeling linearIdentity).send rootChain = rootChain := by
    obtain ⟨h1,h2,h3⟩ := rank_fields rootChain root_member
    change onRanks (imageMask linearIdentity.send) rootChain = rootChain
    simp only [onRanks,image_id _ h1,image_id _ h2,image_id _ h3,Prod.eta]
  have hreach (n : Nat) (seen : List Chain)
      (hr : ∀ t ∈ seen, ∃ f : LinearCodes, (linearRelabeling f).send rootChain = t) :
      ∀ t ∈ reach maximalChains n seen, ∃ f : LinearCodes, (linearRelabeling f).send rootChain = t := by
    induction n generalizing seen with
    | zero => exact hr
    | succ n ih =>
      simp only [reach.eq_2]
      apply ih
      intro y hy
      obtain ⟨hv,h⟩ := List.mem_filter.mp hy
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact hr y (List.contains_iff_mem.mp h)
      · obtain ⟨x,hx,ha⟩ := List.any_eq_true.mp h
        exact linear_extend x y hv ha (hr x hx)
  exact hreach 6 [rootChain] (fun x hx => ⟨linearIdentity,hi.trans (List.mem_singleton.mp hx).symm⟩)
    t (FlagReplay.root_replay_complete t ht)

end SignalY.ExtensionIntervalAudit.FlagTransport

namespace SignalY.ExtensionIntervalAudit

theorem every_pair_reachable_six :
    ∀ s ∈ maximalChains, ∀ t ∈ maximalChains, t ∈ reach maximalChains 6 [s] :=
  FlagTransport.all_pairs_of_root_orbit FlagTransport.root_orbit_covers

theorem distance_upper_six :
    (List.range chainArray.size).all
      (fun i => reachMask neighborMasks 6 (1 <<< i) == fullMask) = true :=
  FlagTransport.upper_mask_of_root_orbit FlagTransport.root_orbit_covers

#print axioms distance_upper_six
end SignalY.ExtensionIntervalAudit
