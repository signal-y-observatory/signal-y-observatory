import SpectrumCommonAnchors
import PopularDifferenceEnergy

/-! Bateman–Katz §6: select a dyadic overlap class among distinct
original offset pairs, then use the already checked eight-address lift
to bound the image under their recovered directed difference. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors
namespace SpectrumOverlapBand

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def distinctPairs (P : Finset G) (j : ℕ) : Finset (G × G) :=
  (band P j ×ˢ band P j).filter fun p => p.1 ≠ p.2

def count (P : Finset G) (p : G × G) : ℕ := (common P p.1 p.2).card

def positivePairs (P : Finset G) (j : ℕ) :=
  (distinctPairs P j).filter fun p => 0 < count P p

def overlapBand (P : Finset G) (j k : ℕ) :=
  (positivePairs P j).filter fun p => Nat.log 2 (count P p)=k

def mass (P : Finset G) (j k : ℕ) : ℕ :=
  ∑ p ∈ overlapBand P j k, count P p

theorem count_le (P : Finset G) (p : G × G) : count P p ≤ P.card := by
  unfold count
  simpa using (card_le_univ (common P p.1 p.2))

theorem distinct_mass (P : Finset G) (j : ℕ) :
    offDiagonal P j = ∑ p ∈ distinctPairs P j, count P p := by
  rw [distinctPairs,sum_filter,sum_product]
  unfold offDiagonal
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  have h : (band P j).erase d = (band P j).filter (fun e => d ≠ e) := by
    ext e
    simp [ne_comm,and_comm]
  rw [h]
  rfl

theorem positive_mass (P : Finset G) (j : ℕ) :
    ∑ p ∈ positivePairs P j, count P p = offDiagonal P j := by
  rw [distinct_mass]
  apply sum_subset (filter_subset _ _)
  intro p hp hnot
  have h : ¬ 0 < count P p := fun h => hnot (mem_filter.mpr ⟨hp,h⟩)
  omega

theorem mass_total (P : Finset G) (j : ℕ) :
    ∑ k ∈ range (bucketCount P), mass P j k = offDiagonal P j := by
  rw [← positive_mass]
  unfold mass overlapBand
  exact sum_fiberwise_of_maps_to
    (fun p _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (count_le P p))))
    (count P)

theorem band_bounds (P : Finset G) (j k : ℕ) (p : G × G) (hp : p∈overlapBand P j k) :
    p.1∈band P j ∧ p.2∈band P j ∧ p.1≠p.2 ∧
      2^k≤count P p ∧ count P p<2^(k+1) := by
  obtain ⟨hp,hlog⟩ := mem_filter.mp hp
  obtain ⟨hp,hpos⟩ := mem_filter.mp hp
  obtain ⟨hp,hne⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have h := (Nat.log_eq_iff (Or.inr ⟨(by decide : 1<2),Nat.ne_of_gt hpos⟩)).1 hlog
  exact ⟨ha,hb,hne,h.1,h.2⟩

theorem popular_overlap (P : Finset G) (j : ℕ) :
    ∃ k∈range (bucketCount P),
      offDiagonal P j ≤ bucketCount P*mass P j k ∧
      offDiagonal P j ≤ bucketCount P*2^(k+1)*(overlapBand P j k).card := by
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range (bucketCount P)) (mass P j)
    ⟨0,mem_range.mpr (by unfold bucketCount; omega)⟩
  have h : offDiagonal P j ≤ bucketCount P*mass P j k := by
    rw [← mass_total]
    calc
      _ ≤ ∑ _l ∈ range (bucketCount P), mass P j k := sum_le_sum hmax
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨k,hk,h,h.trans ?_⟩
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  unfold mass
  calc
    _ ≤ ∑ _p ∈ overlapBand P j k, 2^(k+1) := sum_le_sum fun p hp => (band_bounds P j k p hp).2.2.2.2.le
    _ = _ := by simp [mul_comm]

/-- Count the same original displacement witnesses in the ambient
product and in the subtype encoding used for the Fourier moments. -/
theorem ambient_fiber_count (P : Finset G) (d : G) :
    (PopularDifferenceEnergy.fiber (P ×ˢ P) PopularDifferenceEnergy.diff d).card =
      SpectrumDifferenceFibers.multiplicity P d := by
  unfold SpectrumDifferenceFibers.multiplicity
  symm
  apply card_bij (fun (p : AddressPair P) _ => ((p.1:G),(p.2:G)))
  · intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.property,p.2.property⟩,(mem_filter.mp hp).2⟩
  · intro a _ b _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    exact ⟨(⟨p.1,ha⟩,⟨p.2,hb⟩),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

abbrev Quad (P : Finset G) := (Fin 4 → ↥P) × (Fin 4 → ↥P)
def toOct (P : Finset G) (z : Quad P) : PopularDifferenceEnergy.Octuple G :=
  ((((z.1 0:G),(z.1 1:G)),((z.1 2:G),(z.1 3:G))),
   (((z.2 0:G),(z.2 1:G)),((z.2 2:G),(z.2 3:G))))

/-- The eighth-moment files use two exact encodings of the same eight
original addresses. Match them by a bijection, not an asymptotic claim. -/
theorem sum_energy_match (P : Finset G) :
    (SpectrumFourierMoment.collisions P 4).card = PopularDifferenceEnergy.sumEnergy8 P := by
  unfold PopularDifferenceEnergy.sumEnergy8
  apply card_bij (fun z _ => toOct P z)
  · intro z hz
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(z.1 0).property,(z.1 1).property⟩,
      mem_product.mpr ⟨(z.1 2).property,(z.1 3).property⟩⟩,
      mem_product.mpr ⟨mem_product.mpr ⟨(z.2 0).property,(z.2 1).property⟩,
      mem_product.mpr ⟨(z.2 2).property,(z.2 3).property⟩⟩⟩,?_⟩
    have h := (mem_filter.mp hz).2
    simpa [toOct,PopularDifferenceEnergy.sum4,SpectrumFourierMoment.readSum,Fin.sum_univ_succ,add_assoc] using h
  · intro z _ w _ h
    apply Prod.ext
    · funext i
      apply Subtype.ext
      fin_cases i
      · exact congrArg (fun q : PopularDifferenceEnergy.Octuple G => q.1.1.1) h
      · exact congrArg (fun q : PopularDifferenceEnergy.Octuple G => q.1.1.2) h
      · exact congrArg (fun q : PopularDifferenceEnergy.Octuple G => q.1.2.1) h
      · exact congrArg (fun q : PopularDifferenceEnergy.Octuple G => q.1.2.2) h
    · funext i
      apply Subtype.ext
      fin_cases i
      · exact congrArg (fun q : PopularDifferenceEnergy.Octuple G => q.2.1.1) h
      · exact congrArg (fun q : PopularDifferenceEnergy.Octuple G => q.2.1.2) h
      · exact congrArg (fun q : PopularDifferenceEnergy.Octuple G => q.2.2.1) h
      · exact congrArg (fun q : PopularDifferenceEnergy.Octuple G => q.2.2.2) h
  · intro q hq
    rcases q with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩
    obtain ⟨hm,he⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    obtain ⟨hab,hcd⟩ := mem_product.mp h1
    obtain ⟨hef,hgh⟩ := mem_product.mp h2
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    obtain ⟨he',hf⟩ := mem_product.mp hef
    obtain ⟨hg,hh⟩ := mem_product.mp hgh
    let z : Quad P := (![⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩],![⟨e,he'⟩,⟨f,hf⟩,⟨g,hg⟩,⟨h,hh⟩])
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa [z,SpectrumFourierMoment.readSum,Fin.sum_univ_succ,PopularDifferenceEnergy.sum4,add_assoc] using he
    · rfl

/-- Cauchy on the exact fibers of the difference of offset pairs. -/
theorem image_collision (S : Finset (G × G)) :
    S.card^2 ≤ (S.image PopularDifferenceEnergy.diff).card *
      (PopularDifferenceEnergy.collisions S PopularDifferenceEnergy.diff).card := by
  let f := (PopularDifferenceEnergy.diff : G × G → G)
  let T := S.image f
  let R := PopularDifferenceEnergy.collisions S f
  have hs : S.card = ∑ d ∈ T, (PopularDifferenceEnergy.fiber S f d).card := by
    exact card_eq_sum_card_fiberwise (s := S) (t := T) (f := f) (fun p hp => mem_image.mpr ⟨p,hp,rfl⟩)
  have hr : R.card = ∑ d ∈ T, (PopularDifferenceEnergy.fiber S f d).card^2 := by
    rw [card_eq_sum_card_fiberwise (s := R) (t := T) (f := fun p => f p.1)
      (fun p hp => mem_image.mpr ⟨p.1,(mem_product.mp (mem_filter.mp hp).1).1,rfl⟩)]
    apply sum_congr rfl
    intro d _
    have he : R.filter (fun p => f p.1=d) =
        PopularDifferenceEnergy.fiber S f d ×ˢ PopularDifferenceEnergy.fiber S f d := by
      ext p
      rcases p with ⟨x,y⟩
      simp only [R,PopularDifferenceEnergy.collisions,PopularDifferenceEnergy.fiber,mem_filter,mem_product]
      constructor
      · rintro ⟨⟨⟨hx,hy⟩,hxy⟩,hd⟩
        exact ⟨⟨hx,hd⟩,⟨hy,hxy.symm.trans hd⟩⟩
      · rintro ⟨⟨hx,hxd⟩,⟨hy,hyd⟩⟩
        exact ⟨⟨⟨hx,hy⟩,hxd.trans hyd.symm⟩,hxd⟩
    rw [he,card_product,pow_two]
  change S.card^2 ≤ T.card*R.card
  rw [hs,hr]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) T 1 (fun d => (PopularDifferenceEnergy.fiber S f d).card)

/-- The selected class inherits the existing four-independent-pair
lift. Restricting label pairs never adds new collisions. -/
theorem recovered_image_bound (P : Finset G) (j k : ℕ) :
    (2^j)^4*(overlapBand P j k).card^2 ≤
      ((overlapBand P j k).image PopularDifferenceEnergy.diff).card *
      (SpectrumFourierMoment.collisions P 4).card := by
  let S := overlapBand P j k
  let D := band P j
  let f := (PopularDifferenceEnergy.diff : G × G → G)
  have hsub : S ⊆ D ×ˢ D := fun p hp =>
    mem_product.mpr ⟨(band_bounds P j k p hp).1,(band_bounds P j k p hp).2.1⟩
  have hD : ∀ d∈D, 2^j≤(PopularDifferenceEnergy.fiber (P ×ˢ P) f d).card := by
    intro d hd
    rw [ambient_fiber_count]
    exact (mem_filter.mp hd).2.1
  have hl := PopularDifferenceEnergy.lift_energy P D hD
  rw [PopularDifferenceEnergy.energy8_eq_sum,← sum_energy_match] at hl
  have hmon : (PopularDifferenceEnergy.collisions S f).card ≤ PopularDifferenceEnergy.energy4 D := by
    apply card_le_card
    intro q hq
    obtain ⟨hmem,he⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := mem_product.mp hmem
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hsub h1,hsub h2⟩,he⟩
  have hc := image_collision S
  change (2^j)^4*S.card^2 ≤ (S.image f).card*(SpectrumFourierMoment.collisions P 4).card
  calc
    _ ≤ (2^j)^4*((S.image f).card*(PopularDifferenceEnergy.collisions S f).card) :=
      Nat.mul_le_mul_left _ hc
    _ = (S.image f).card*((PopularDifferenceEnergy.collisions S f).card*(2^j)^4) := by ring
    _ ≤ (S.image f).card*(PopularDifferenceEnergy.energy4 D*(2^j)^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmon)
    _ ≤ _ := Nat.mul_le_mul_left _ hl

theorem recovered_nonzero (P : Finset G) (j k : ℕ) (d : G)
    (hd : d∈(overlapBand P j k).image PopularDifferenceEnergy.diff) :
    d≠0 ∧ 2^k≤SpectrumDifferenceFibers.multiplicity P d := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  have h := band_bounds P j k p hp
  exact ⟨sub_ne_zero.mpr h.2.2.1,h.2.2.2.1.trans (shared_le_multiplicity P p.1 p.2)⟩

/-- One selected overlap class, with its exact nonzero image and
eighth-moment charge on the same retained spectrum. -/
theorem overlap_handoff (P : Finset G) (j : ℕ) :
    ∃ k∈range (bucketCount P),
      offDiagonal P j≤bucketCount P*2^(k+1)*(overlapBand P j k).card ∧
      (2^j)^4*(overlapBand P j k).card^2≤
        ((overlapBand P j k).image PopularDifferenceEnergy.diff).card*
          (SpectrumFourierMoment.collisions P 4).card ∧
      ∀ d∈(overlapBand P j k).image PopularDifferenceEnergy.diff,
        d≠0 ∧ 2^k≤SpectrumDifferenceFibers.multiplicity P d := by
  obtain ⟨k,hk,_,hm⟩ := popular_overlap P j
  exact ⟨k,hk,hm,recovered_image_bound P j k,recovered_nonzero P j k⟩

#print axioms overlap_handoff
#print axioms mass_total
#print axioms popular_overlap
#print axioms ambient_fiber_count
#print axioms sum_energy_match
#print axioms image_collision
#print axioms recovered_image_bound
#print axioms recovered_nonzero
end SpectrumOverlapBand
