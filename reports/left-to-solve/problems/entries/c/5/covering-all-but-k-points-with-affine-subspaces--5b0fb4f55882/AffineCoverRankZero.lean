import AffineCoverLines

/-! Rank-zero flats are singletons. The entire avoiding family is forced,
not merely bounded. In higher rank each move has fixed capacity. -/
namespace SignalY.AffineCover
open Finset
open scoped BigOperators
noncomputable section

theorem binary_singleton_flat (n : ℕ) (x : V n) :
    ({x} : Finset (V n)) ∈ affineFlats n n := by
  classical
  unfold affineFlats
  refine mem_filter.mpr ⟨mem_univ _, affineSpan (ZMod 2) ({x} : Set (V n)),
    ⟨x, mem_affineSpan _ (Set.mem_singleton _)⟩, ?_, ?_⟩
  · rw [direction_affineSpan, vectorSpan_singleton, finrank_bot, Nat.sub_self]
  · rw [AffineSubspace.coe_affineSpan_singleton]
    simp

theorem binary_point_iff (n : ℕ) (S : Finset (V n)) :
    S ∈ affineFlats n n ↔ S.card = 1 := by
  constructor
  · intro h
    rw [flat_card h, Nat.sub_self, pow_zero]
  · intro h
    obtain ⟨x,rfl⟩ := card_eq_one.mp h
    exact binary_singleton_flat n x

/-- The only permissible point cover with this exact omission. -/
def pointCover {n : ℕ} (B : Finset (V n)) : Finset (Finset (V n)) :=
  (univ \ B).image singleton

theorem point_cover_union {n : ℕ} (B : Finset (V n)) :
    (pointCover B).biUnion id = univ \ B := by
  classical
  ext x
  simp only [pointCover, mem_biUnion, mem_image, id_eq]
  constructor
  · rintro ⟨S,⟨y,hy,rfl⟩,hx⟩
    simpa using (show y = x → x ∈ univ \ B from fun he => he ▸ hy) (mem_singleton.mp hx).symm
  · intro hx
    exact ⟨{x},⟨x,hx,rfl⟩,mem_singleton_self x⟩

theorem point_cover_valid {n : ℕ} (B : Finset (V n)) :
    pointCover B ⊆ affineFlats n n ∧ omitted (pointCover B) = B := by
  classical
  constructor
  · intro S hS
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    exact binary_singleton_flat n x
  · rw [omitted,point_cover_union]
    ext x
    simp

theorem point_cover_card {n : ℕ} (B : Finset (V n)) :
    (pointCover B).card = 2^n-B.card := by
  classical
  rw [pointCover,card_image_of_injective _ (fun x y h => by simpa using h),
    binary_complement_card]

theorem point_cover_unique {n : ℕ} (B : Finset (V n)) (H : Finset (Finset (V n)))
    (hH : H ⊆ affineFlats n n) (hB : omitted H = B) :
    H = pointCover B := by
  classical
  have hUnion : H.biUnion id = univ \ B := by
    rw [← hB]
    ext x
    simp [omitted]
  ext S
  constructor
  · intro hS
    obtain ⟨x,rfl⟩ := card_eq_one.mp ((binary_point_iff n S).mp (hH hS))
    apply mem_image.mpr
    exact ⟨x,by rw [← hUnion]; exact mem_biUnion.mpr ⟨{x},hS,mem_singleton_self x⟩,rfl⟩
  · intro hS
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    rw [← hUnion] at hx
    obtain ⟨T,hT,hxT⟩ := mem_biUnion.mp hx
    obtain ⟨y,rfl⟩ := card_eq_one.mp ((binary_point_iff n T).mp (hH hT))
    have he : x = y := mem_singleton.mp hxT
    rwa [he]

theorem point_cover_minimum_k {n k : ℕ} (hk : k ≤ 2^n) :
    (∃ H ⊆ affineFlats n n, (omitted H).card = k ∧ H.card = 2^n-k) ∧
      ∀ H ⊆ affineFlats n n, (omitted H).card = k → H.card = 2^n-k := by
  classical
  have hk' : k ≤ (univ : Finset (V n)).card := by rwa [binary_space_card]
  obtain ⟨B,_,hB⟩ := exists_subset_card_eq hk'
  have h := point_cover_valid B
  refine ⟨⟨pointCover B,h.1,by rw [h.2,hB],by rw [point_cover_card,hB]⟩,?_⟩
  intro H hH hcard
  rw [point_cover_unique (omitted H) H hH rfl,point_cover_card,hcard]

/-- In every rank the total point capacity limits the number covered. -/
theorem flat_cover_capacity {n d : ℕ} (H : Finset (Finset (V n)))
    (hH : H ⊆ affineFlats n d) :
    (H.biUnion id).card ≤ H.card * 2^(n-d) := by
  classical
  calc
    _ ≤ ∑ S ∈ H, (id S).card := card_biUnion_le
    _ = ∑ _S ∈ H, 2^(n-d) :=
      Finset.sum_congr rfl (fun S hS => flat_card (hH hS))
    _ = _ := by simp

theorem exact_cover_capacity {n d : ℕ} (B : Finset (V n))
    (H : Finset (Finset (V n))) (hH : H ⊆ affineFlats n d)
    (hB : omitted H = B) :
    2^n-B.card ≤ H.card * 2^(n-d) := by
  classical
  have h := flat_cover_capacity H hH
  have he : H.biUnion id = univ \ B := by
    rw [← hB]
    ext x
    simp [omitted]
  rwa [he,binary_complement_card] at h

/-- For a nonempty complement, some actual original flat must lie entirely
inside it. In particular one cannot cover fewer points than one flat. -/
theorem nonempty_cover_lower {n d : ℕ} (B : Finset (V n))
    (H : Finset (Finset (V n))) (hH : H ⊆ affineFlats n d)
    (hB : omitted H = B) (hp : 0 < (univ \ B).card) :
    2^(n-d) ≤ (univ \ B).card := by
  classical
  have he : H.biUnion id = univ \ B := by
    rw [← hB]
    ext x
    simp [omitted]
  obtain ⟨x,hx⟩ := card_pos.mp hp
  rw [← he] at hx
  obtain ⟨S,hS,_⟩ := mem_biUnion.mp hx
  have hsub : S ⊆ univ \ B := by
    intro y hy
    rw [← he]
    exact mem_biUnion.mpr ⟨S,hS,hy⟩
  rw [← flat_card (hH hS)]
  exact card_le_card hsub

/-- At exactly one flat's worth of points, geometric shape, not cardinality
alone, determines whether the omission is attainable. -/
theorem one_flat_gate {n d : ℕ} (B : Finset (V n))
    (hp : (univ \ B).card = 2^(n-d)) :
    (∃ H ⊆ affineFlats n d, omitted H = B) ↔
      (univ \ B) ∈ affineFlats n d := by
  classical
  constructor
  · rintro ⟨H,hH,hB⟩
    have he : H.biUnion id = univ \ B := by
      rw [← hB]
      ext x
      simp [omitted]
    have hpos : 0 < (univ \ B).card := by rw [hp]; positivity
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    rw [← he] at hx
    obtain ⟨S,hS,_⟩ := mem_biUnion.mp hx
    have hsub : S ⊆ univ \ B := by
      intro y hy
      rw [← he]
      exact mem_biUnion.mpr ⟨S,hS,hy⟩
    have hEq : S = univ \ B :=
      eq_of_subset_of_card_le hsub (by rw [hp,flat_card (hH hS)])
    exact hEq ▸ hH hS
  · intro h
    refine ⟨{univ \ B},?_,?_⟩
    · intro S hS
      rwa [mem_singleton.mp hS]
    · rw [omitted,singleton_biUnion,id_eq]
      ext x
      simp

end
end SignalY.AffineCover

#print axioms SignalY.AffineCover.binary_singleton_flat
#print axioms SignalY.AffineCover.binary_point_iff
#print axioms SignalY.AffineCover.point_cover_union
#print axioms SignalY.AffineCover.point_cover_valid
#print axioms SignalY.AffineCover.point_cover_card
#print axioms SignalY.AffineCover.point_cover_unique
#print axioms SignalY.AffineCover.point_cover_minimum_k
#print axioms SignalY.AffineCover.flat_cover_capacity
#print axioms SignalY.AffineCover.exact_cover_capacity
#print axioms SignalY.AffineCover.nonempty_cover_lower
#print axioms SignalY.AffineCover.one_flat_gate
