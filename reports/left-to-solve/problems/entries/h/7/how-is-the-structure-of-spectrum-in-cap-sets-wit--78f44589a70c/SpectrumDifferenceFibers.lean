import SpectrumFourierMoment
import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.Additive.Energy

/-! Bateman–Katz Section 6: lock the original pair displacement.
The four-address sum collision is equivalent to two equal-displacement
pairs; no representative is substituted for an original address.
Each positive multiplicity belongs to one exact dyadic bucket. -/

noncomputable section
open scoped Classical BigOperators
open Finset SpectrumFourierMoment

namespace SpectrumDifferenceFibers

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev AddressPair (P : Finset G) := ↥P × ↥P

def displacement (P : Finset G) (p : AddressPair P) : G := (p.1:G)-(p.2:G)

def fiber (P : Finset G) (d : G) : Finset (AddressPair P) :=
  univ.filter fun p => displacement P p=d

def multiplicity (P : Finset G) (d : G) : ℕ := (fiber P d).card

def support (P : Finset G) : Finset G := univ.filter fun d => 0<multiplicity P d

def sameDisplacement (P : Finset G) : Finset (AddressPair P × AddressPair P) :=
  univ.filter fun z => displacement P z.1=displacement P z.2

/-- Reorder all four addresses, preserving both ordered pairs. -/
def pairEquiv (P : Finset G) :
    ((Fin 2 → ↥P) × (Fin 2 → ↥P)) ≃ (AddressPair P × AddressPair P) where
  toFun a := ((a.1 0,a.2 0),(a.2 1,a.1 1))
  invFun z := (fun i => Fin.cases z.1.1 (fun _ => z.2.2) i,
    fun i => Fin.cases z.1.2 (fun _ => z.2.1) i)
  left_inv a := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv z := by rfl

theorem pairEquiv_mem (P : Finset G) (a : (Fin 2 → ↥P) × (Fin 2 → ↥P)) :
    a∈collisions P 2 ↔ pairEquiv P a∈sameDisplacement P := by
  constructor
  · intro h
    have hs := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (a.1 0:G)-(a.2 0:G)=(a.2 1:G)-(a.1 1:G)
    rw [sub_eq_sub_iff_add_eq_add]
    simpa [readSum,Fin.sum_univ_two,add_comm] using hs
  · intro h
    have hs := (mem_filter.mp h).2
    change (a.1 0:G)-(a.2 0:G)=(a.2 1:G)-(a.1 1:G) at hs
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [readSum,Fin.sum_univ_two,add_comm] using sub_eq_sub_iff_add_eq_add.mp hs

/-- The displacement lock is exactly the original four-point condition. -/
theorem collision_eq_same (P : Finset G) :
    (collisions P 2).card=(sameDisplacement P).card :=
  card_equiv (pairEquiv P) (pairEquiv_mem P)

theorem same_fiber_product (P : Finset G) (d : G) :
    (sameDisplacement P).filter (fun z => displacement P z.1=d) =
      (fiber P d) ×ˢ (fiber P d) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hc,h1⟩ := mem_filter.mp hz
    have he := (mem_filter.mp hc).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,
      mem_filter.mpr ⟨mem_univ _,he.symm.trans h1⟩⟩
  · intro hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    have ha := (mem_filter.mp h1).2
    have hb := (mem_filter.mp h2).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha.trans hb.symm⟩,ha⟩

theorem multiplicity_sum (P : Finset G) : ∑ d : G, multiplicity P d=P.card^2 := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (AddressPair P)))
    (t := (univ : Finset G)) (f := displacement P) (fun _ _ => mem_univ _)
  simpa [multiplicity,fiber,Fintype.card_prod,pow_two] using h.symm

/-- Exact E4 identity, including repeated points and the zero displacement. -/
theorem energy_by_displacement (P : Finset G) :
    (collisions P 2).card=∑ d : G, multiplicity P d^2 := by
  rw [collision_eq_same]
  rw [card_eq_sum_card_fiberwise (t := (univ : Finset G))
    (f := fun z : AddressPair P × AddressPair P => displacement P z.1) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro d _
  rw [same_fiber_product]
  simpa only [multiplicity,pow_two] using card_product (fiber P d) (fiber P d)

theorem energy_on_support (P : Finset G) :
    (collisions P 2).card=∑ d ∈ support P, multiplicity P d^2 := by
  rw [energy_by_displacement]
  symm
  apply sum_subset (filter_subset _ _)
  intro d _ hd
  have h : multiplicity P d=0 := by
    have hn : ¬0<multiplicity P d := by simpa [support] using hd
    omega
  simp [h]

theorem multiplicity_le_card (P : Finset G) (d : G) : multiplicity P d≤P.card := by
  unfold multiplicity
  rw [← Fintype.card_coe P,← card_univ]
  apply card_le_card_of_injOn (fun p : AddressPair P => p.1)
  · exact fun _ _ => mem_univ _
  · intro a ha b hb hab
    apply Prod.ext hab
    apply Subtype.ext
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    change (a.1:G)-(a.2:G)=(b.1:G)-(b.2:G) at he
    change a.1=b.1 at hab
    rw [hab] at he
    exact sub_right_inj.mp he

def band (P : Finset G) (j : ℕ) : Finset G :=
  (support P).filter fun d => 2^j≤multiplicity P d ∧ multiplicity P d<2^(j+1)

def bandEnergy (P : Finset G) (j : ℕ) : ℕ :=
  ∑ d ∈ band P j, multiplicity P d^2

def graphPairs (P : Finset G) (j : ℕ) : Finset (AddressPair P) :=
  univ.filter fun p => displacement P p∈band P j

def bucketCount (P : Finset G) : ℕ := Nat.log 2 P.card+1

theorem band_log (P : Finset G) (j : ℕ) :
    band P j=(support P).filter fun d => Nat.log 2 (multiplicity P d)=j := by
  ext d
  simp only [band,mem_filter]
  constructor
  · rintro ⟨hd,hbounds⟩
    have hp : multiplicity P d≠0 := by
      have h : 0<multiplicity P d := (mem_filter.mp hd).2
      omega
    exact ⟨hd,(Nat.log_eq_iff (Or.inr ⟨(by decide : 1<2),hp⟩)).2 hbounds⟩
  · rintro ⟨hd,hlog⟩
    have hp : multiplicity P d≠0 := by
      have h : 0<multiplicity P d := (mem_filter.mp hd).2
      omega
    exact ⟨hd,(Nat.log_eq_iff (Or.inr ⟨(by decide : 1<2),hp⟩)).1 hlog⟩

/-- Every supported displacement is counted in exactly one band. -/
theorem band_energy_total (P : Finset G) :
    ∑ j ∈ range (bucketCount P), bandEnergy P j=(collisions P 2).card := by
  unfold bandEnergy
  simp_rw [band_log]
  rw [energy_on_support]
  exact sum_fiberwise_of_maps_to
    (fun d _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (multiplicity_le_card P d))))
    (fun d => multiplicity P d^2)

theorem graph_card (P : Finset G) (j : ℕ) :
    (graphPairs P j).card=∑ d ∈ band P j, multiplicity P d := by
  rw [card_eq_sum_card_fiberwise (s := graphPairs P j) (t := band P j) (f := displacement P) (fun p hp => (mem_filter.mp hp).2)]
  apply sum_congr rfl
  intro d hd
  apply congrArg Finset.card
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
  · intro hp
    have he := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩,he⟩

theorem band_energy_bounds (P : Finset G) (j : ℕ) :
    2^j*(graphPairs P j).card≤bandEnergy P j ∧
    bandEnergy P j≤2^(j+1)*(graphPairs P j).card := by
  rw [graph_card,bandEnergy,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro d hd
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (mem_filter.mp hd).2.1
  · apply sum_le_sum
    intro d hd
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (mem_filter.mp hd).2.2.le

/-- One bucket captures at least the average energy, with no
unproved asymptotic or implicit logarithmic factor. -/
theorem popular_band (P : Finset G) :
    ∃ j∈range (bucketCount P),
      (collisions P 2).card≤bucketCount P*bandEnergy P j ∧
      (collisions P 2).card≤bucketCount P*2^(j+1)*(graphPairs P j).card := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (bucketCount P)) (bandEnergy P)
    ⟨0,mem_range.mpr (by unfold bucketCount; omega)⟩
  have h : (collisions P 2).card≤bucketCount P*bandEnergy P j := by
    rw [← band_energy_total]
    calc
      _ ≤ ∑ _i ∈ range (bucketCount P), bandEnergy P j := sum_le_sum hmax
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨j,hj,h,?_⟩
  exact h.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (band_energy_bounds P j).2)

/-- The fixed first-address degree is the sum of multiplicities over
its original second addresses. This has the same count as the earlier
quadruple participation filter. -/
def firstQuadruples (P : Finset G) (a : ↥P) :
    Finset ((Fin 2 → ↥P) × (Fin 2 → ↥P)) :=
  (collisions P 2).filter fun z => (z.1 0:G)=(a:G)

def firstDisplacements (P : Finset G) (a : ↥P) :
    Finset (AddressPair P × AddressPair P) :=
  (sameDisplacement P).filter fun z => z.1.1=a

theorem first_count_eq (P : Finset G) (a : ↥P) :
    (firstQuadruples P a).card=(firstDisplacements P a).card := by
  apply card_equiv (pairEquiv P)
  intro z
  constructor
  · intro hz
    obtain ⟨hc,ha⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(pairEquiv_mem P z).mp hc,Subtype.ext ha⟩
  · intro hz
    obtain ⟨hc,ha⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(pairEquiv_mem P z).mpr hc,congrArg Subtype.val ha⟩

theorem fixed_pair_count (P : Finset G) (a b : ↥P) :
    ((firstDisplacements P a).filter (fun z => z.1.2=b)).card =
      multiplicity P ((a:G)-(b:G)) := by
  unfold multiplicity
  apply card_bij (fun z _ => z.2)
  · intro z hz
    simp only [firstDisplacements,sameDisplacement,mem_filter,mem_univ,true_and] at hz
    obtain ⟨⟨h,ha⟩,hb⟩ := hz
    rcases z with ⟨⟨x,y⟩,q⟩
    dsimp at ha hb
    subst x
    subst y
    exact mem_filter.mpr ⟨mem_univ _,h.symm⟩
  · intro z hz z' hz' he
    simp only [firstDisplacements,sameDisplacement,mem_filter,mem_univ,true_and] at hz hz'
    obtain ⟨⟨_,ha⟩,hb⟩ := hz
    obtain ⟨⟨_,ha'⟩,hb'⟩ := hz'
    exact Prod.ext (Prod.ext (ha.trans ha'.symm) (hb.trans hb'.symm)) he
  · intro q hq
    refine ⟨((a,b),q),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hq).2.symm⟩,rfl⟩,rfl⟩

theorem first_degree_sum (P : Finset G) (a : ↥P) :
    (firstQuadruples P a).card=∑ b : ↥P, multiplicity P ((a:G)-(b:G)) := by
  rw [first_count_eq]
  rw [card_eq_sum_card_fiberwise (t := (univ : Finset ↥P))
    (f := fun z : AddressPair P × AddressPair P => z.1.2) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro b _
  exact fixed_pair_count P a b

def neighbors (P : Finset G) (j : ℕ) (a : ↥P) : Finset ↥P :=
  univ.filter fun b => (a:G)-(b:G)∈band P j

theorem row_degree_bound (P : Finset G) (j : ℕ) (a : ↥P) :
    2^j*(neighbors P j a).card≤(firstQuadruples P a).card := by
  rw [first_degree_sum]
  calc
    _ = ∑ _b ∈ neighbors P j a, 2^j := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ ∑ b ∈ neighbors P j a, multiplicity P ((a:G)-(b:G)) :=
      sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp hb).2).2.1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem graph_degree_sum (P : Finset G) (j : ℕ) :
    (graphPairs P j).card=∑ a : ↥P, (neighbors P j a).card := by
  rw [card_eq_sum_card_fiberwise (t := (univ : Finset ↥P))
    (f := fun p : AddressPair P => p.1) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro a _
  apply card_bij (fun p _ => p.2)
  · intro p hp
    have ha := (mem_filter.mp hp).2
    have hd := (mem_filter.mp (mem_filter.mp hp).1).2
    rw [displacement,ha] at hd
    exact mem_filter.mpr ⟨mem_univ _,hd⟩
  · intro p hp q hq h
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
  · intro b hb
    exact ⟨(a,b),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩,rfl⟩

#print axioms pairEquiv_mem
#print axioms collision_eq_same
#print axioms energy_by_displacement
#print axioms multiplicity_le_card
#print axioms band_energy_total
#print axioms popular_band
#print axioms first_degree_sum
#print axioms row_degree_bound
#print axioms graph_degree_sum
end SpectrumDifferenceFibers
