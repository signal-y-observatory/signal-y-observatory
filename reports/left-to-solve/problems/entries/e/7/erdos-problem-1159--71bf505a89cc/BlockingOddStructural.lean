import BlockingOddParabolas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-! General obstruction for a bounded collection of pure quadratic
graphs in odd characteristic. The classical Weil character-sum
estimate is an explicit numerical input, not an additional axiom.
Everything from that input to the original missed lines is checked. -/
namespace Erdos1159OddStructural
open scoped Classical BigOperators
open Finset Erdos1159ThreeParabolas Erdos1159OddParabolas
variable {F : Type*} [Field F] [Fintype F]

def disc (c b : F) : F := 1+4*c*b

noncomputable def chi (c b : F) : ℝ := (quadraticChar F (disc c b) : ℤ)

noncomputable def weight (T : Finset F) (b : F) : ℝ :=
  ∏ c∈T, (1-chi c b)

noncomputable def term (U : Finset F) : ℝ :=
  ∑ b : F, ∏ c∈U, -chi c b

def Missed (T : Finset F) (a b : F) : Prop :=
  ∀ c∈T, ∀ x, reading c a x≠b

omit [Fintype F] in
/-- A discriminant is zero at its unique original intercept. -/
theorem root_recover (c b : F) (hc : c≠0) (h2 : (2:F)≠0)
    (h : disc c b=0) : b=-(4*c)⁻¹ := by
  have h4 : (4:F)=2*2 := by ring
  have hn : 4*c≠0 := by rw [h4]; exact mul_ne_zero (mul_ne_zero h2 h2) hc
  have hm : b*(4*c) = -1 := by unfold disc at h; linear_combination h
  have he : b=(-1)/(4*c) := (eq_div_iff hn).mpr hm
  simpa [div_eq_mul_inv] using he

omit [Fintype F] in
/-- Distinct nonzero coefficients have distinct discriminant roots. -/
theorem root_injective (c d : F) (h2 : (2:F)≠0)
    (h : -(4*c)⁻¹=-(4*d)⁻¹) : c=d := by
  have h4 : (4:F)≠0 := by
    have he : (4:F)=2*2 := by ring
    rw [he]; exact mul_ne_zero h2 h2
  have hv : (4*c)⁻¹=(4*d)⁻¹ := neg_injective h
  have he : 4*c=4*d := by simpa using congrArg Inv.inv hv
  exact mul_left_cancel₀ h4 he

theorem chi_bounds (c b : F) : -(1:ℝ)≤chi c b ∧ chi c b≤1 := by
  by_cases hz : disc c b=0
  · simp [chi,hz]
  · rcases quadraticChar_dichotomy hz with h|h <;> simp [chi,h]

/-- A negative character is exactly a genuinely missed intercept,
rather than a zero discriminant or a repeated root. -/
theorem missed_character (c b : F) (hc : c≠0) (h2 : (2:F)≠0) :
    (¬∃ x, reading c 1 x=b) ↔ chi c b=-1 := by
  rw [complete_square c 1 b hc h2]
  have hs : (∃ y : F,y^2=(1:F)^2+4*c*b) ↔ IsSquare (disc c b) := by
    simp only [disc,IsSquare,pow_two,one_mul,eq_comm]
  rw [hs,←quadraticChar_neg_one_iff_not_isSquare]
  constructor <;> intro h
  · simp [chi,h]
  · unfold chi at h
    exact_mod_cast h

theorem weight_bounds (T : Finset F) (b : F) :
    0≤weight T b ∧ weight T b≤(2:ℝ)^T.card := by
  unfold weight
  constructor
  · apply Finset.prod_nonneg
    intro c _
    have h := (chi_bounds c b).2
    linarith
  · calc
      _ ≤ ∏ _c∈T,(2:ℝ) := by
        apply Finset.prod_le_prod
        · intro c _; have h := (chi_bounds c b).2; linarith
        · intro c _; have h := (chi_bounds c b).1; linarith
      _ = _ := by simp

/-- The product expansion uses every subset exactly once. -/
theorem weight_expansion (T : Finset F) :
    ∑ b : F, weight T b = ∑ U∈T.powerset, term U := by
  have hb (b : F) : weight T b=∑ U∈T.powerset,∏ c∈U,-chi c b := by
    unfold weight
    simpa only [sub_eq_add_neg] using (Finset.prod_one_add (f:=fun c=> -chi c b) T)
  simp only [hb,term]
  rw [Finset.sum_comm]

theorem term_empty : term (∅ : Finset F)=(Fintype.card F:ℝ) := by
  simp [term]

/-- The terms are usual character sums up to a fixed sign. -/
theorem character_product (U : Finset F) (b : F) :
    (∏ c∈U,-chi c b)=(-1:ℝ)^U.card *
      (quadraticChar F (∏ c∈U,disc c b):ℤ) := by
  induction U using Finset.induction_on with
  | empty => simp [chi]
  | insert c U hc ih =>
    rw [Finset.prod_insert hc,Finset.prod_insert hc,Finset.card_insert_of_notMem hc,
      ih,pow_succ,map_mul,Int.cast_mul]
    unfold chi
    ring

noncomputable def roots (T : Finset F) : Finset F :=
  T.image (fun c=> -(4*c)⁻¹)

noncomputable def missedSet (T : Finset F) : Finset F :=
  Finset.univ.filter (fun b => Missed T 1 b)

noncomputable def exceptional (T : Finset F) : Finset F :=
  roots T ∪ missedSet T

/-- Positive weight is supported on the missed intercepts and at
most k exceptional discriminant roots. -/
theorem weight_upper (T : Finset F) (hT : ∀ c∈T,c≠0) (h2 : (2:F)≠0) :
    ∑ b : F,weight T b≤((missedSet T).card+(T.card:ℝ))*2^T.card := by
  have hz (b : F) (hb : b∉exceptional T) : weight T b=0 := by
    have hbR : b∉roots T := fun h=>hb (Finset.mem_union_left _ h)
    have h : ¬Missed T 1 b := by
      intro hm
      exact hb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩))
    unfold Missed at h
    push Not at h
    obtain ⟨c,hc,x,hx⟩ := h
    have hne : disc c b≠0 := by
      intro hd
      exact hbR (Finset.mem_image.mpr ⟨c,hc,(root_recover c b (hT c hc) h2 hd).symm⟩)
    have hs : IsSquare (disc c b) := by
      obtain ⟨y,hy⟩ := (complete_square c 1 b (hT c hc) h2).mp ⟨x,hx⟩
      exact ⟨y,by simpa [disc,pow_two] using hy.symm⟩
    have hc1 : chi c b=1 := by simp [chi,(quadraticChar_one_iff_isSquare hne).mpr hs]
    unfold weight
    exact Finset.prod_eq_zero hc (by rw [hc1,sub_self])
  have hrow (b : F) : weight T b ≤ (if b∈exceptional T then (2:ℝ)^T.card else 0) := by
    by_cases hb : b∈exceptional T
    · simpa [hb] using (weight_bounds T b).2
    · simp [hb,hz b hb]
  calc
    _ ≤ ∑ b : F, if b∈exceptional T then (2:ℝ)^T.card else 0 :=
      Finset.sum_le_sum (fun b _=>hrow b)
    _ = ∑ _b∈exceptional T,(2:ℝ)^T.card := by
      rw [←Finset.sum_filter]
      congr 1
      ext b; simp
    _ = ((exceptional T).card:ℝ)*2^T.card := by simp
    _ ≤ _ := by
      have hc : (roots T).card≤T.card :=
        Finset.card_image_le (s:=T) (f:=fun c=> -(4*c)⁻¹)
      have he : (exceptional T).card≤(missedSet T).card+T.card := by
        have hh := Finset.card_union_le (roots T) (missedSet T)
        change (exceptional T).card≤_ at hh
        omega
      have he' : ((exceptional T).card:ℝ)≤(missedSet T).card+(T.card:ℝ) := by exact_mod_cast he
      exact mul_le_mul_of_nonneg_right he' (by positivity)

theorem no_miss_upper (T : Finset F) (hT : ∀ c∈T,c≠0) (h2 : (2:F)≠0)
    (hno : ¬∃ b, Missed T 1 b) :
    ∑ b : F,weight T b≤(T.card:ℝ)*2^T.card := by
  have he : missedSet T=∅ := by
    ext b
    simp only [missedSet,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.notMem_empty,iff_false]
    intro hb
    exact hno ⟨b,hb⟩
  have hh := weight_upper T hT h2
  rw [he,Finset.card_empty,Nat.cast_zero,zero_add] at hh
  exact hh

/-- The signed sum over nonempty subsets is controlled by the
classical Weil bound. Here M=√q and the bound is supplied as data. -/
theorem weil_lower (T : Finset F) (M : ℝ) (hM : 0≤M)
    (hWeil : ∀ U∈T.powerset.erase ∅, |term U|≤(U.card:ℝ)*M) :
    (Fintype.card F:ℝ)-(2^T.card-1)*(T.card:ℝ)*M≤∑ b : F,weight T b := by
  have hrow (U : Finset F) (hU : U∈T.powerset.erase ∅) :
      -(T.card:ℝ)*M≤term U := by
    have hc : (U.card:ℝ)≤T.card := by
      exact_mod_cast Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2)
    have hneg := (abs_le.mp (hWeil U hU)).1
    have hmul := mul_le_mul_of_nonneg_right hc hM
    linarith
  have hs := Finset.sum_le_sum (s:=T.powerset.erase ∅) (fun U hU=>hrow U hU)
  have hempty : (∅ : Finset F)∈T.powerset := by simp
  have he := Finset.sum_erase_add T.powerset term hempty
  rw [term_empty,←weight_expansion] at he
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hempty,
    Finset.card_powerset] at hs
  have hpos : 0<2^T.card := by positivity
  have hp : 1≤2^T.card := by omega
  rw [Nat.cast_sub hp,Nat.cast_pow,Nat.cast_one] at hs
  norm_num at hs
  rw [term_empty,←weight_expansion] at hs
  nlinarith only [hs]

/-- A coarse but explicit lower bound on the number of genuine
missed intercepts, with no independence assumption. -/
theorem missed_count_lower (T : Finset F) (hT : ∀ c∈T,c≠0) (h2 : (2:F)≠0)
    (M : ℝ) (hM : 0≤M)
    (hWeil : ∀ U∈T.powerset.erase ∅, |term U|≤(U.card:ℝ)*M) :
    (Fintype.card F:ℝ)/2^T.card-(T.card:ℝ)*(M+1)≤(missedSet T).card := by
  have hlo := weil_lower T M hM hWeil
  have hhi := weight_upper T hT h2
  have hp : (0:ℝ)≤(T.card:ℝ)*M := by positivity
  have hpos : (0:ℝ)<2^T.card := by positivity
  have hh : (Fintype.card F:ℝ)≤
      ((missedSet T).card+(T.card:ℝ)*(M+1))*2^T.card := by
    nlinarith only [hlo,hhi,hp]
  have hd := (div_le_iff₀ hpos).mpr hh
  linarith

/-- An explicit large-field test. If q exceeds the root allowance
and the coarse Weil error, a genuinely missed intercept exists. -/
theorem common_miss (T : Finset F) (hT : ∀ c∈T,c≠0) (h2 : (2:F)≠0)
    (M : ℝ) (hM : 0≤M)
    (hWeil : ∀ U∈T.powerset.erase ∅, |term U|≤(U.card:ℝ)*M)
    (hlarge : (2:ℝ)^T.card*(T.card:ℝ)*(M+1)<Fintype.card F) :
    ∃ b, Missed T 1 b := by
  by_contra hn
  have hlo := weil_lower T M hM hWeil
  have hhi := no_miss_upper T hT h2 hn
  have hp : (0:ℝ)≤(T.card:ℝ)*M := by positivity
  nlinarith only [hlo,hhi,hlarge,hp]

omit [Fintype F] in
/-- The same missing relation lifts to every nonzero slope. -/
theorem missed_all_slopes (T : Finset F) (b a : F) (ha : a≠0)
    (h : Missed T 1 b) : Missed T a (a^2*b) := by
  intro c hc x hx
  have he : a*(x/a)=x := by field_simp [ha]
  have hs := slope_scale c a (x/a)
  rw [he,hx] at hs
  exact h c hc (x/a) (mul_left_cancel₀ (pow_ne_zero 2 ha) hs.symm)

/-- The general cap obstruction, given the Weil estimate on the
explicit squarefree products. The number of infinity directions
allowed by the cap is smaller than the number of missed slopes. -/
theorem pure_family_obstruction (T D : Finset F) (C : ℕ)
    (hT : ∀ c∈T,c≠0) (h2 : (2:F)≠0)
    (hD : D.card≤C) (hq : C+1<Fintype.card F)
    (M : ℝ) (hM : 0≤M)
    (hWeil : ∀ U∈T.powerset.erase ∅, |term U|≤(U.card:ℝ)*M)
    (hlarge : (2:ℝ)^T.card*(T.card:ℝ)*(M+1)<Fintype.card F) :
    ∃ a, a≠0 ∧ a∉D ∧ ∃ b, Missed T a b := by
  obtain ⟨b,hb⟩ := common_miss T hT h2 M hM hWeil hlarge
  have ha : ∃ a : F,a≠0 ∧ a∉D := by
    by_contra! h
    have hsub : (Finset.univ : Finset F).erase 0⊆D := by
      intro a ha; exact h a (Finset.mem_erase.mp ha).1
    have hh := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at hh
    omega
  obtain ⟨a,ha,haD⟩ := ha
  exact ⟨a,ha,haD,a^2*b,missed_all_slopes T b a ha hb⟩

/-- Recover actual affine point membership, not just the set of
projected readings. -/
noncomputable def graphFamily (T : Finset F) : Finset (F×F) := T.biUnion graph

theorem missed_actual (T : Finset F) (a b : F) (h : Missed T a b) :
    ¬∃ p∈graphFamily T,p.2-a*p.1=b := by
  rintro ⟨p,hp,hl⟩
  obtain ⟨c,hc,hp⟩ := Finset.mem_biUnion.mp hp
  apply h c hc p.1
  unfold reading
  rw [←(graph_mem c p).mp hp]
  exact hl

/-- The vertical line at x=1 sees all the distinct coefficients.
A cap C forces T.card≤C even if its infinity point is omitted. -/
theorem vertical_one_count (T : Finset F) :
    ((graphFamily T).filter fun p => p.1=1).card=T.card := by
  have he : ((graphFamily T).filter fun p => p.1=1)=T.image (fun c => (1,c)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
      obtain ⟨c,hc,hp⟩ := Finset.mem_biUnion.mp hp
      have hy := (graph_mem c p).mp hp
      rw [hx,one_pow,mul_one] at hy
      exact Finset.mem_image.mpr ⟨c,hc,Prod.ext hx.symm hy.symm⟩
    · intro hp
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨c,hc,(graph_mem c _).mpr (by simp)⟩,rfl⟩
  rw [he,Finset.card_image_of_injective]
  intro c d h
  exact congrArg Prod.snd h

/-- A uniform explicit threshold in terms of the cap alone. -/
theorem large_field_threshold (k C : ℕ) (q r : ℝ) (hk : k≤C)
    (hr : 0≤r) (hqr : r^2=q)
    (hq : ((2:ℝ)^(C+1)*((C:ℝ)+1))^2<q) :
    (2:ℝ)^k*(k:ℝ)*(r+1)<q := by
  let A : ℝ := 2^C
  have hA : 1≤A := by
    dsimp [A]
    exact one_le_pow₀ (by norm_num)
  have hApos : 0<A := by linarith
  have hC : 0≤(C:ℝ) := by positivity
  have hB : 0≤2*A*((C:ℝ)+1) := by positivity
  have hb : (2*A*((C:ℝ)+1))^2<q := by
    simpa [A,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hq
  have hrbig : 2*A*((C:ℝ)+1)<r := by
    by_contra! h
    have hh := mul_self_le_mul_self hr h
    nlinarith only [hh,hb,hqr]
  have hA1 := mul_nonneg (sub_nonneg.mpr hA) hC
  have hr1 : 1≤r := by nlinarith only [hrbig,hA,hC,hA1]
  have hrpos : 0<r := by linarith
  have hz : 2*A*(C:ℝ)<r := by nlinarith only [hrbig,hA]
  have hpow : (2:ℝ)^k≤A := by
    dsimp [A]
    exact pow_le_pow_right₀ (by norm_num) hk
  have hk' : (k:ℝ)≤C := by exact_mod_cast hk
  have hmul : (2:ℝ)^k*(k:ℝ)≤A*(C:ℝ) :=
    mul_le_mul hpow hk' (by positivity) (le_of_lt hApos)
  calc
    _ ≤ A*(C:ℝ)*(r+1) := mul_le_mul_of_nonneg_right hmul (by positivity)
    _ ≤ (2*A*(C:ℝ))*r := by
      have hh := mul_le_mul_of_nonneg_left (show r+1≤2*r by linarith) (mul_nonneg (le_of_lt hApos) hC)
      nlinarith only [hh]
    _ < r*r := mul_lt_mul_of_pos_right hz hrpos
    _ = q := by nlinarith only [hqr]

/-- The fixed-cap family fails at every sufficiently large odd
field, given the classical character-sum estimate. The final
witness is an original finite-slope line with no affine point and
no selected direction point at infinity. -/
theorem fixed_cap_large_odd (T D : Finset F) (C : ℕ)
    (hT : ∀ c∈T,c≠0) (h2 : (2:F)≠0)
    (hvertical : ((graphFamily T).filter fun p => p.1=1).card≤C)
    (hD : D.card≤C) (hq : C+1<Fintype.card F)
    (hsize : ((2:ℝ)^(C+1)*((C:ℝ)+1))^2 < (Fintype.card F:ℝ))
    (hWeil : ∀ U∈T.powerset.erase ∅,
      |term U|≤(U.card:ℝ)*Real.sqrt (Fintype.card F:ℝ)) :
    ∃ a : F,a≠0 ∧ a∉D ∧ ∃ b, ¬∃ p∈graphFamily T,p.2-a*p.1=b := by
  have hk : T.card≤C := by simpa only [vertical_one_count T] using hvertical
  have hlo : (0:ℝ)≤Real.sqrt (Fintype.card F:ℝ) := Real.sqrt_nonneg _
  have hlarge := large_field_threshold T.card C (Fintype.card F:ℝ)
    (Real.sqrt (Fintype.card F:ℝ)) hk hlo (Real.sq_sqrt (by positivity)) hsize
  obtain ⟨a,ha,haD,b,hb⟩ := pure_family_obstruction T D C hT h2 hD hq
    (Real.sqrt (Fintype.card F:ℝ)) hlo hWeil hlarge
  exact ⟨a,ha,haD,b,missed_actual T a b hb⟩

#print axioms fixed_cap_large_odd
#print axioms missed_actual
#print axioms vertical_one_count
#print axioms large_field_threshold
#print axioms root_recover
#print axioms root_injective
#print axioms chi_bounds
#print axioms missed_character
#print axioms weight_bounds
#print axioms weight_expansion
#print axioms character_product
#print axioms weight_upper
#print axioms no_miss_upper
#print axioms missed_count_lower
#print axioms weil_lower
#print axioms common_miss
#print axioms missed_all_slopes
#print axioms pure_family_obstruction
end Erdos1159OddStructural
