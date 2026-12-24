import AffineGluing
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! Finite gluing certificates retain the actual labeled points and actual
intersection copies. Rank alone is used only after their spans are certified. -/
namespace SignalY.AffineGluingRank
noncomputable section

open SignalY.AffineGluing Module Submodule LinearMap

def restrictedForget {ι : Type*} {n : ℕ} (A : ι → Set (Pt n)) :
    carrier A →ₗ[ℝ] Hom n :=
  (forget ι n).comp (carrier A).subtype

def lostSpace {ι : Type*} {n : ℕ} (A : ι → Set (Pt n)) :
    Submodule ℝ (Labelled ι n) := carrier A ⊓ ker (forget ι n)

/-- The lost relation lives on the original marked point span, not the
kernel of the unrestricted ambient coordinate sum. -/
def kernelChart {ι : Type*} {n : ℕ} (A : ι → Set (Pt n)) :
    ↥(ker (restrictedForget A)) ≃ₗ[ℝ] ↥(lostSpace A) where
  toFun v := ⟨v.val.val, ⟨v.val.property, v.property⟩⟩
  invFun w := ⟨⟨w.val, w.property.1⟩, w.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restricted_nullity {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]
    (S : Submodule ℝ V) (T : V →ₗ[ℝ] W) :
    finrank ℝ (range (T.comp S.subtype)) + finrank ℝ (ker (T.comp S.subtype)) =
      finrank ℝ S :=
  LinearMap.finrank_range_add_finrank_ker (T.comp S.subtype)

theorem lost_dimension {ι : Type*} [Finite ι] {n : ℕ} (A : ι → Set (Pt n)) :
    finrank ℝ (range (restrictedForget A)) + finrank ℝ (lostSpace A) =
      finrank ℝ (carrier A) := by
  have hh := restricted_nullity (V := Labelled ι n) (W := Hom n) (carrier A) (forget ι n)
  change finrank ℝ (range (restrictedForget A)) +
      finrank ℝ (ker (restrictedForget A)) = finrank ℝ (carrier A) at hh
  rw [(kernelChart A).finrank_eq] at hh
  exact hh

theorem rank_gate {ι : Type*} [Finite ι] {n : ℕ} (A : ι → Set (Pt n)) :
    (∀ f : ι → Pt n →ᵃ[ℝ] ℝ, compatible A f → glued A f) ↔
    finrank ℝ (overlaps A) + finrank ℝ (range (restrictedForget A)) =
      finrank ℝ (carrier A) := by
  rw [universal_gluing_iff]
  change lostSpace A = overlaps A ↔ _
  have hdim := lost_dimension A
  constructor
  · intro he
    rw [he] at hdim
    omega
  · intro h
    have hle : overlaps A ≤ lostSpace A := overlaps_valid A
    have heq : finrank ℝ (overlaps A) = finrank ℝ (lostSpace A) := by omega
    exact (Submodule.eq_of_le_of_finrank_eq hle heq).symm

/-- Existence of finite columns drawn from the actual source points and
actual shared points, even if the domains themselves are infinite sets. -/
theorem exact_columns {ι : Type*} [Finite ι] {n : ℕ} (A : ι → Set (Pt n)) :
    ∃ (p : Fin (finrank ℝ (carrier A)) → Labelled ι n)
      (o : Fin (finrank ℝ (overlaps A)) → Labelled ι n),
      (∀ k, ∃ i x, x ∈ A i ∧ p k = mark i x) ∧
      (∀ k, ∃ i j x, x ∈ A i ∧ x ∈ A j ∧ o k = mark i x - mark j x) ∧
      span ℝ (Set.range p) = carrier A ∧
      span ℝ (Set.range o) = overlaps A := by
  classical
  obtain ⟨p,hp,hps,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    {v : Labelled ι n | ∃ i x, x ∈ A i ∧ v = mark i x}
  obtain ⟨o,ho,hos,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    {v : Labelled ι n | ∃ i j x, x ∈ A i ∧ x ∈ A j ∧ v = mark i x - mark j x}
  exact ⟨p,o,hp,ho,hps,hos⟩

/-- Coordinate matrices carry the original columns. Any invertible linear
chart of the ambient space gives the same column rank. -/
def columnMatrix {V : Type*} [AddCommGroup V] [Module ℝ V] {d k : ℕ}
    (e : V ≃ₗ[ℝ] (Fin d → ℝ)) (v : Fin k → V) : Matrix (Fin d) (Fin k) ℝ :=
  fun i j => e (v j) i

theorem column_rank_exact {V : Type*} [AddCommGroup V] [Module ℝ V] {d k : ℕ}
    (e : V ≃ₗ[ℝ] (Fin d → ℝ)) (v : Fin k → V) :
    (columnMatrix e v).rank = finrank ℝ (span ℝ (Set.range v)) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have h : Set.range (columnMatrix e v).col = e '' Set.range v := by
    change Set.range (fun j => e (v j)) = _
    exact Set.range_comp' e v
  rw [h]
  change finrank ℝ (span ℝ ((e : V →ₗ[ℝ] (Fin d → ℝ)) '' Set.range v)) = _
  rw [← Submodule.map_span]
  exact e.finrank_map_eq _

theorem image_columns_exact {ι : Type*} {n k : ℕ}
    (A : ι → Set (Pt n)) (p : Fin k → Labelled ι n)
    (hp : span ℝ (Set.range p) = carrier A) :
    span ℝ (Set.range fun j => forget ι n (p j)) = range (restrictedForget A) := by
  rw [Set.range_comp', ← Submodule.map_span, hp, restrictedForget, LinearMap.range_comp,
    Submodule.range_subtype]

/-- A matrix rank identity, using exact spanning witnesses. The first
matrix has marked-point columns, the second their unlabelled images,
and the third differences of actual copies in pairwise overlaps. -/
theorem matrix_gate {ι : Type*} [Finite ι] {n k l d h : ℕ}
    (A : ι → Set (Pt n)) (p : Fin k → Labelled ι n) (o : Fin l → Labelled ι n)
    (e : Labelled ι n ≃ₗ[ℝ] (Fin d → ℝ)) (eH : Hom n ≃ₗ[ℝ] (Fin h → ℝ))
    (hp : span ℝ (Set.range p) = carrier A)
    (ho : span ℝ (Set.range o) = overlaps A) :
    (∀ f : ι → Pt n →ᵃ[ℝ] ℝ, compatible A f → glued A f) ↔
    (columnMatrix e o).rank +
      (columnMatrix eH (fun j => forget ι n (p j))).rank = (columnMatrix e p).rank := by
  rw [column_rank_exact, column_rank_exact, column_rank_exact, hp, ho,
    image_columns_exact A p hp]
  exact rank_gate A

/-- Concrete two-domain example: two intervals meet, but their local affine
readings can agree at the single common point without one global reading. -/
def twoDomains (b : Bool) : Set (Pt 1) :=
  if b then {x | 1 ≤ x 0 ∧ x 0 ≤ 2} else {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

def twoReads (b : Bool) : Pt 1 →ᵃ[ℝ] ℝ :=
  if b then affineReading (((-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).coprod
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
  else AffineMap.const ℝ (Pt 1) 0

theorem twoReads_true (x : Pt 1) : twoReads true x = x 0 - 1 := by
  simp [twoReads,affineReading_eval,LinearMap.coprod_apply,sub_eq_add_neg,add_comm]

theorem twoReads_false (x : Pt 1) : twoReads false x = 0 := by
  simp [twoReads]

theorem twoDomains_convex (b : Bool) : Convex ℝ (twoDomains b) := by
  let ev : Pt 1 →ₗ[ℝ] ℝ := LinearMap.proj 0
  cases b
  · exact (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).linear_preimage ev
  · exact (convex_Icc (𝕜 := ℝ) (1:ℝ) 2).linear_preimage ev

theorem twoDomains_meet : ∃ x : Pt 1, x ∈ twoDomains false ∩ twoDomains true := by
  refine ⟨fun _ => 1,?_⟩
  simp [twoDomains]

theorem twoReads_compatible : compatible twoDomains twoReads := by
  intro i j x hi hj
  cases i <;> cases j
  · rfl
  · rw [twoReads_false,twoReads_true]
    simp [twoDomains] at hi hj
    linarith [hi.2,hj.1]
  · rw [twoReads_true,twoReads_false]
    simp [twoDomains] at hi hj
    linarith [hi.1,hj.2]
  · rfl

theorem twoReads_not_glued : ¬ glued twoDomains twoReads := by
  rintro ⟨g,hg⟩
  have h0 := hg false 0 (by norm_num [twoDomains])
  rw [twoReads_false] at h0
  let one : Pt 1 := fun _ => 1
  let two : Pt 1 := fun _ => 2
  have h1 := hg false one (by norm_num [twoDomains,one])
  rw [twoReads_false] at h1
  have h2 := hg true two (by norm_num [twoDomains,two])
  rw [twoReads_true] at h2
  have hlin1 := congrFun g.decomp one
  have hlin2 := congrFun g.decomp two
  change g one = g.linear one + g 0 at hlin1
  change g two = g.linear two + g 0 at hlin2
  have he : two = (2:ℝ) • one := by ext i; norm_num [two,one]
  have hz : g.linear two = (2:ℝ) * g.linear one := by
    calc
      g.linear two = g.linear ((2:ℝ) • one) := congrArg g.linear he
      _ = (2:ℝ) • g.linear one := map_smul _ _ _
      _ = (2:ℝ) * g.linear one := rfl
  rw [hz] at hlin2
  change g two = (2:ℝ)-1 at h2
  linarith

theorem connected_pair_not_sufficient :
    (∃ x : Pt 1, x ∈ twoDomains false ∩ twoDomains true) ∧
      ¬ (∀ f : Bool → Pt 1 →ᵃ[ℝ] ℝ, compatible twoDomains f → glued twoDomains f) := by
  refine ⟨twoDomains_meet,?_⟩
  intro h
  exact twoReads_not_glued (h twoReads twoReads_compatible)

end
end SignalY.AffineGluingRank

#print axioms SignalY.AffineGluingRank.lost_dimension
#print axioms SignalY.AffineGluingRank.rank_gate
#print axioms SignalY.AffineGluingRank.exact_columns
#print axioms SignalY.AffineGluingRank.column_rank_exact
#print axioms SignalY.AffineGluingRank.image_columns_exact
#print axioms SignalY.AffineGluingRank.matrix_gate
#print axioms SignalY.AffineGluingRank.twoDomains_convex
#print axioms SignalY.AffineGluingRank.twoDomains_meet
#print axioms SignalY.AffineGluingRank.twoReads_compatible
#print axioms SignalY.AffineGluingRank.twoReads_not_glued
#print axioms SignalY.AffineGluingRank.connected_pair_not_sufficient
