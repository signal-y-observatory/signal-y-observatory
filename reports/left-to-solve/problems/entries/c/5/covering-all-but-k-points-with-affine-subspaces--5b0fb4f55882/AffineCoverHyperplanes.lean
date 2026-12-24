import AffineCoverRankTwo
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-! Exact binary hyperplane covers are intersections of complementary affine
equations. The minimum is the rank of the recovered quotient, not the
number of possibly redundant equations presented by a cover. -/
namespace SignalY.AffineCover
open Finset
noncomputable section

abbrev K := ZMod 2

theorem ambient_rank (n : ℕ) : Module.finrank K (V n) = n := by
  rw [Module.finrank_pi, Fintype.card_fin]

theorem binary_other (x y : K) : x ≠ y ↔ x = y+1 := by
  fin_cases x <;> fin_cases y
  · change (0 : ZMod 2) ≠ 0 ↔ 0 = 0+1
    decide
  · change (0 : ZMod 2) ≠ 1 ↔ 0 = 1+1
    decide
  · change (1 : ZMod 2) ≠ 0 ↔ 1 = 0+1
    decide
  · change (1 : ZMod 2) ≠ 1 ↔ 1 = 1+1
    decide

theorem binary_agree_of_avoid {x y b : K} (hx : x ≠ b) (hy : y ≠ b) : x = y := by
  rw [(binary_other x b).mp hx,(binary_other y b).mp hy]

/-- Retain the actual direction as the kernel of the quotient coordinates. -/
theorem quotient_chart {n r : ℕ} (D : Submodule K (V n))
    (hr : Module.finrank K D + r = n) :
    ∃ f : V n →ₗ[K] V r, Function.Surjective f ∧ LinearMap.ker f = D := by
  have hd := D.finrank_quotient_add_finrank
  rw [ambient_rank] at hd
  have he : Module.finrank K ((V n) ⧸ D) = Module.finrank K (V r) := by
    rw [ambient_rank]
    omega
  let e := LinearEquiv.ofFinrankEq ((V n) ⧸ D) (V r) he
  refine ⟨e.toLinearMap.comp D.mkQ,e.surjective.comp D.mkQ_surjective,?_⟩
  ext x
  change e (D.mkQ x) = 0 ↔ x ∈ D
  rw [← e.map_zero, e.injective.eq_iff]
  exact (Submodule.Quotient.mk_eq_zero D)

theorem coordinate_surj {n r : ℕ} (f : V n →ₗ[K] V r)
    (hf : Function.Surjective f) (i : Fin r) :
    Function.Surjective ((LinearMap.proj i : V r →ₗ[K] K).comp f) := by
  intro b
  obtain ⟨x,hx⟩ := hf (fun _ => b)
  exact ⟨x,congrFun hx i⟩

def level {n : ℕ} (f : V n →ₗ[K] K) (b : K) : Finset (V n) :=
  univ.filter fun x => f x = b

theorem mem_level {n : ℕ} (f : V n →ₗ[K] K) (b : K) (x : V n) :
    x ∈ level f b ↔ f x = b := by simp [level]

theorem level_hyperplane {n : ℕ} (_hn : 0 < n) (f : V n →ₗ[K] K)
    (hf : Function.Surjective f) (b : K) : level f b ∈ affineFlats n 1 := by
  classical
  obtain ⟨a,ha⟩ := hf b
  let A : AffineSubspace K (V n) :=
    { carrier := {x | f x = b}
      smul_vsub_vadd_mem' := by
        intro t x y z hx hy hz
        change f (t • (x-y)+z) = b
        change f x = b at hx
        change f y = b at hy
        change f z = b at hz
        simp [map_add,map_smul,map_sub,hx,hy,hz] }
  have haA : a ∈ A := ha
  have hD : A.direction = LinearMap.ker f := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v haA,LinearMap.mem_ker]
    change f (v+a)=b ↔ f v=0
    simp [map_add,ha]
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_self,ambient_rank] at hr
  have hR : Module.finrank K A.direction = n-1 := by
    rw [hD]
    change 1 + Module.finrank K (LinearMap.ker f) = n at hr
    exact (Nat.add_sub_cancel_left 1 (Module.finrank K (LinearMap.ker f))).symm.trans (congrArg (fun t : ℕ => t-1) hr)
  unfold affineFlats
  refine mem_filter.mpr ⟨mem_univ _,A,⟨a,haA⟩,hR,?_⟩
  ext x
  exact mem_level f b x

/-- Actual nonempty affine hyperplanes are precisely single surjective
binary coordinate levels. -/
theorem hyperplane_level {n : ℕ} (hn : 0 < n) {S : Finset (V n)}
    (hS : S ∈ affineFlats n 1) :
    ∃ f : V n →ₗ[K] K, ∃ b : K, Function.Surjective f ∧ S = level f b := by
  classical
  unfold affineFlats at hS
  obtain ⟨A,⟨a,ha⟩,hr,hA⟩ := (mem_filter.mp hS).2
  change Module.finrank K A.direction = n-1 at hr
  obtain ⟨g,hg,hker⟩ := quotient_chart (r := 1) A.direction (by rw [hr]; exact Nat.sub_add_cancel (by omega))
  let f : V n →ₗ[K] K := (LinearMap.proj (0 : Fin 1)).comp g
  refine ⟨f,f a,coordinate_surj g hg 0,?_⟩
  ext x
  rw [mem_level]
  change x ∈ (S : Set (V n)) ↔ f x = f a
  rw [hA]
  have hx : x ∈ A ↔ x-a ∈ A.direction := by
    rw [← AffineSubspace.vadd_mem_iff_mem_direction (x-a) ha]
    change x ∈ A ↔ (x-a)+a ∈ A
    simp
  change x ∈ A ↔ _
  rw [hx,← hker,LinearMap.mem_ker,map_sub,sub_eq_zero]
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h

theorem complement_level {n : ℕ} (f : V n →ₗ[K] K) (b : K) :
    univ \ level f b = level f (b+1) := by
  ext x
  simp [mem_level,binary_other]

theorem hyperplane_complement {n : ℕ} (hn : 0 < n) {S : Finset (V n)}
    (hS : S ∈ affineFlats n 1) : univ \ S ∈ affineFlats n 1 := by
  obtain ⟨f,b,hf,rfl⟩ := hyperplane_level hn hS
  rw [complement_level]
  exact level_hyperplane hn f hf _

/-- If a nonempty omission is obtained by m hyperplanes, its actual
direction codimension r is at most m. -/
theorem hyperplane_cover_rank {n : ℕ} (hn : 0 < n)
    (H : Finset (Finset (V n))) (hH : H ⊆ affineFlats n 1)
    (B : Finset (V n)) (hB : omitted H = B) (hBn : B.Nonempty) :
    ∃ r ≤ H.card, r ≤ n ∧ B ∈ affineFlats n r := by
  classical
  obtain ⟨a,ha⟩ := hBn
  have hLevel : ∀ S : H, ∃ f : V n →ₗ[K] K, ∃ b : K,
      Function.Surjective f ∧ (S : Finset (V n)) = level f b :=
    fun S => hyperplane_level hn (hH S.property)
  choose f b hf he using hLevel
  let F : V n →ₗ[K] (H → K) := LinearMap.pi f
  have hmem : ∀ x, x ∈ B ↔ F x = F a := by
    intro x
    have avoid : ∀ y, y ∈ B ↔ ∀ S : H, f S y ≠ b S := by
      intro y
      rw [← hB]
      simp only [omitted,mem_sdiff,mem_univ,true_and,mem_biUnion,not_exists]
      constructor
      · intro h S hEq
        have hh : y ∈ (S : Finset (V n)) := by rw [he S,mem_level]; exact hEq
        exact h S ⟨S.property,hh⟩
      · intro h S hs
        have hh := h ⟨S,hs.1⟩
        apply hh
        have hm : y ∈ (⟨S,hs.1⟩ : H).val := hs.2
        rw [he ⟨S,hs.1⟩,mem_level] at hm
        exact hm
    rw [avoid]
    constructor
    · intro hx
      funext S
      exact binary_agree_of_avoid (hx S) ((avoid a).mp ha S)
    · intro hx S
      have hEq : f S x = f S a := congrFun hx S
      rw [hEq]
      exact (avoid a).mp ha S
  let r := Module.finrank K (LinearMap.range F)
  have hr : r + Module.finrank K (LinearMap.ker F) = n := by
    have h := F.finrank_range_add_finrank_ker
    rwa [ambient_rank] at h
  have hbound := (LinearMap.range F).finrank_le
  rw [Module.finrank_pi,Fintype.card_coe] at hbound
  have hrn : r ≤ n := by omega
  let e : ↥B ≃ LinearMap.ker F :=
    { toFun := fun x => ⟨(x : V n)-a,by rw [LinearMap.mem_ker,map_sub,(hmem _).mp x.property,sub_self]⟩
      invFun := fun v => ⟨(v : V n)+a,by
        apply (hmem _).mpr
        rw [map_add,show F (v : V n)=0 from v.property,zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel (x : V n) a)
      right_inv := fun v => Subtype.ext (add_sub_cancel_right (v : V n) a) }
  have hcard : B.card = 2^(n-r) := by
    rw [← Fintype.card_coe,Fintype.card_congr e,Module.card_eq_pow_finrank (K := K),ZMod.card]
    congr 1
    omega
  have hclosure : displacementClosed B := by
    intro x hx y hy z hz
    apply (hmem _).mpr
    rw [map_add,map_sub,(hmem _).mp hx,(hmem _).mp hy,(hmem _).mp hz,sub_self,zero_add]
  exact ⟨r,hbound,hrn,(flat_iff_card_and_displacements n r B).mpr ⟨hcard,hclosure⟩⟩

/-- Every actual affine flat of codimension d is omitted by at most d
hyperplanes, using the independent quotient coordinates of its direction. -/
theorem hyperplane_cover_construct {n d : ℕ} (hn : 0 < n) (hd : d ≤ n)
    (B : Finset (V n)) (hB : B ∈ affineFlats n d) :
    ∃ H ⊆ affineFlats n 1, omitted H = B ∧ H.card ≤ d := by
  classical
  unfold affineFlats at hB
  obtain ⟨A,⟨a,ha⟩,hr,hA⟩ := (mem_filter.mp hB).2
  change Module.finrank K A.direction = n-d at hr
  obtain ⟨g,hg,hker⟩ := quotient_chart (r := d) A.direction (by rw [hr]; exact Nat.sub_add_cancel hd)
  let f (i : Fin d) : V n →ₗ[K] K := (LinearMap.proj i).comp g
  let S (i : Fin d) := level (f i) (f i a + 1)
  let H := (univ : Finset (Fin d)).image S
  have hs : H ⊆ affineFlats n 1 := by
    intro T hT
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    exact level_hyperplane hn (f i) (coordinate_surj g hg i) _
  have hmem : ∀ x, x ∈ B ↔ g x = g a := by
    intro x
    change x ∈ (B : Set (V n)) ↔ _
    rw [hA]
    have hx : x ∈ A ↔ x-a ∈ A.direction := by
      rw [← AffineSubspace.vadd_mem_iff_mem_direction (x-a) ha]
      change x ∈ A ↔ (x-a)+a ∈ A
      simp
    change x ∈ A ↔ _
    rw [hx,← hker,LinearMap.mem_ker,map_sub,sub_eq_zero]
  refine ⟨H,hs,?_,?_⟩
  · ext x
    rw [hmem]
    simp only [omitted,mem_sdiff,mem_univ,true_and,mem_biUnion,not_exists]
    constructor
    · intro hx
      funext i
      by_contra hne
      have hxi : f i x = f i a + 1 := (binary_other _ _).mp hne
      exact hx (S i) ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(mem_level _ _ _).mpr hxi⟩
    · intro hx T hT
      obtain ⟨i,_,rfl⟩ := mem_image.mp hT.1
      have heq : f i x = f i a := congrFun hx i
      have hne : f i x ≠ f i a := (binary_other _ _).mpr ((mem_level _ _ _).mp hT.2)
      exact hne heq
  · exact card_image_le.trans (by simp)

theorem flat_codim_unique {n d r : ℕ} (hd : d ≤ n) (hr : r ≤ n)
    {B : Finset (V n)} (h1 : B ∈ affineFlats n d) (h2 : B ∈ affineFlats n r) : d=r := by
  have h := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) ((flat_card h1).symm.trans (flat_card h2))
  omega

theorem hyperplane_minimum {n d : ℕ} (hn : 0 < n) (hd : d ≤ n)
    (B : Finset (V n)) (hB : B ∈ affineFlats n d) :
    (∃ H ⊆ affineFlats n 1, omitted H = B ∧ H.card = d) ∧
      ∀ H ⊆ affineFlats n 1, omitted H = B → d ≤ H.card := by
  have hb : B.Nonempty := card_pos.mp (by rw [flat_card hB]; positivity)
  have hl : ∀ H ⊆ affineFlats n 1, omitted H = B → d ≤ H.card := by
    intro H hH he
    obtain ⟨r,hr,hrn,hBr⟩ := hyperplane_cover_rank hn H hH B he hb
    rwa [← flat_codim_unique hd hrn hB hBr] at hr
  obtain ⟨H,hH,he,hc⟩ := hyperplane_cover_construct hn hd B hB
  exact ⟨⟨H,hH,he,le_antisymm hc (hl H hH he)⟩,hl⟩

theorem hyperplane_nonempty_iff {n : ℕ} (hn : 0 < n) (B : Finset (V n)) (hb : B.Nonempty) :
    (∃ H ⊆ affineFlats n 1, omitted H = B) ↔ ∃ d ≤ n, B ∈ affineFlats n d := by
  constructor
  · rintro ⟨H,hH,hB⟩
    obtain ⟨d,_,hd,h⟩ := hyperplane_cover_rank hn H hH B hB hb
    exact ⟨d,hd,h⟩
  · rintro ⟨d,hd,h⟩
    obtain ⟨H,hH,he,_⟩ := hyperplane_cover_construct hn hd B h
    exact ⟨H,hH,he⟩

theorem hyperplane_empty_minimum {n : ℕ} (hn : 0 < n) :
    (∃ H ⊆ affineFlats n 1, omitted H = ∅ ∧ H.card = 2) ∧
      ∀ H ⊆ affineFlats n 1, omitted H = ∅ → 2 ≤ H.card := by
  classical
  let i : Fin n := ⟨0,hn⟩
  let f : V n →ₗ[K] K := LinearMap.proj i
  have hf : Function.Surjective f := fun b => ⟨fun _ => b,rfl⟩
  have h0 := level_hyperplane hn f hf 0
  have h1 := level_hyperplane hn f hf 1
  have hne : level f 0 ≠ level f 1 := by
    intro h
    obtain ⟨x,hx⟩ := hf 0
    have hm := (mem_level f 0 x).mpr hx
    rw [h,mem_level,hx] at hm
    exact zero_ne_one hm
  have hCover : omitted {level f 0, level f 1} = ∅ := by
    ext x
    simp only [omitted,mem_sdiff,mem_univ,true_and,notMem_empty,iff_false,not_not]
    rw [biUnion_insert,singleton_biUnion,id_eq,id_eq,mem_union,mem_level,mem_level]
    by_cases h : f x = 0
    · exact Or.inl h
    · exact Or.inr (by simpa using (binary_other _ _).mp h)
  constructor
  · refine ⟨{level f 0,level f 1},?_,hCover,by simp [hne]⟩
    intro S hS
    rcases mem_insert.mp hS with rfl | hS
    · exact h0
    · rw [mem_singleton.mp hS]; exact h1
  · intro H hH he
    have h := exact_cover_capacity (∅ : Finset (V n)) H hH he
    simp only [card_empty,Nat.sub_zero] at h
    have hpow : 2^n = 2 * 2^(n-1) := by
      conv_lhs => rw [show n = (n-1)+1 by omega,pow_succ,mul_comm]
    have hpos : 0 < 2^(n-1) := by positivity
    rw [hpow] at h
    exact Nat.le_of_mul_le_mul_right h (by positivity)

/-- A coordinate projection gives actual flats of every permissible rank. -/
theorem exists_binary_flat (n d : ℕ) (hd : d ≤ n) :
    ∃ B : Finset (V n), B ∈ affineFlats n d := by
  classical
  let g : V n →ₗ[K] V d :=
    LinearMap.pi (fun i : Fin d => LinearMap.proj (Fin.castLE hd i))
  have hg : Function.Surjective g := by
    intro y
    let x : V n := fun j => if h : j.val < d then y ⟨j.val,h⟩ else 0
    refine ⟨x,?_⟩
    funext i
    change x (Fin.castLE hd i) = y i
    simp [x,Fin.castLE,i.isLt]
  let D := LinearMap.ker g
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg,finrank_top,ambient_rank,ambient_rank] at h
  have hD : Module.finrank K D = n-d := by
    change d + Module.finrank K D = n at h
    exact (Nat.add_sub_cancel_left d (Module.finrank K D)).symm.trans
      (congrArg (fun t : ℕ => t-d) h)
  let B : Finset (V n) := univ.filter (fun x => x ∈ D)
  refine ⟨B,?_⟩
  unfold affineFlats
  refine mem_filter.mpr ⟨mem_univ _,D.toAffineSubspace,⟨0,D.zero_mem⟩,?_,?_⟩
  · rw [Submodule.toAffineSubspace_direction]
    exact hD
  · ext x
    simp [B]

theorem hyperplane_possible_k {n k : ℕ} (hn : 0 < n) :
    (∃ H ⊆ affineFlats n 1, (omitted H).card = k) ↔
      k = 0 ∨ ∃ d ≤ n, k = 2^(n-d) := by
  classical
  constructor
  · rintro ⟨H,hH,hk⟩
    by_cases hz : k = 0
    · exact Or.inl hz
    · have hb : (omitted H).Nonempty := card_pos.mp (by omega)
      obtain ⟨d,_,hd,hB⟩ := hyperplane_cover_rank hn H hH (omitted H) rfl hb
      exact Or.inr ⟨d,hd,hk.symm.trans (flat_card hB)⟩
  · rintro (rfl | ⟨d,hd,rfl⟩)
    · obtain ⟨⟨H,hH,hB,_⟩,_⟩ := hyperplane_empty_minimum hn
      exact ⟨H,hH,by simp [hB]⟩
    · obtain ⟨B,hB⟩ := exists_binary_flat n d hd
      obtain ⟨⟨H,hH,he,_⟩,_⟩ := hyperplane_minimum hn hd B hB
      exact ⟨H,hH,by rw [he,flat_card hB]⟩

theorem hyperplane_minimum_k {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    (∃ H ⊆ affineFlats n 1, (omitted H).card = 2^(n-d) ∧ H.card = d) ∧
      ∀ H ⊆ affineFlats n 1, (omitted H).card = 2^(n-d) → d ≤ H.card := by
  classical
  obtain ⟨B,hB⟩ := exists_binary_flat n d hd
  obtain ⟨⟨H,hH,he,hcard⟩,_⟩ := hyperplane_minimum hn hd B hB
  refine ⟨⟨H,hH,by rw [he,flat_card hB],hcard⟩,?_⟩
  intro G hG hk
  have hb : (omitted G).Nonempty := card_pos.mp (by rw [hk]; positivity)
  obtain ⟨r,hr,hrn,hBr⟩ := hyperplane_cover_rank hn G hG (omitted G) rfl hb
  have h := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) (hk.symm.trans (flat_card hBr))
  have heq : d = r := by omega
  rwa [heq]

end
end SignalY.AffineCover

#print axioms SignalY.AffineCover.ambient_rank
#print axioms SignalY.AffineCover.binary_other
#print axioms SignalY.AffineCover.binary_agree_of_avoid
#print axioms SignalY.AffineCover.quotient_chart
#print axioms SignalY.AffineCover.coordinate_surj
#print axioms SignalY.AffineCover.mem_level
#print axioms SignalY.AffineCover.level_hyperplane
#print axioms SignalY.AffineCover.hyperplane_level
#print axioms SignalY.AffineCover.complement_level
#print axioms SignalY.AffineCover.hyperplane_complement
#print axioms SignalY.AffineCover.hyperplane_cover_rank
#print axioms SignalY.AffineCover.hyperplane_cover_construct
#print axioms SignalY.AffineCover.flat_codim_unique
#print axioms SignalY.AffineCover.hyperplane_minimum
#print axioms SignalY.AffineCover.hyperplane_nonempty_iff
#print axioms SignalY.AffineCover.hyperplane_empty_minimum

#print axioms SignalY.AffineCover.exists_binary_flat
#print axioms SignalY.AffineCover.hyperplane_possible_k
#print axioms SignalY.AffineCover.hyperplane_minimum_k
