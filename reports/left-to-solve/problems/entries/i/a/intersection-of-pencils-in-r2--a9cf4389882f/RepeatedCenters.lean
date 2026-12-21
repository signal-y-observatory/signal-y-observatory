import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set

namespace RepeatedCenters

abbrev Plane := ℝ × ℝ
abbrev Line := AffineSubspace ℝ Plane
noncomputable section

def a : Plane := (1,0)
def b : Plane := (0,1)
def o : Plane := 0

def E (i : ℕ) : ℝ := 2 ^ i
lemma Epos (i : ℕ) : 0 < E i := by unfold E; positivity

def D (i j : ℕ) : ℝ := 1 + E i + E j
lemma Dpos (i j : ℕ) : 0 < D i j := by
  unfold D
  have := Epos i
  have := Epos j
  positivity

def grid (i j : ℕ) : Plane := (E i / D i j, E j / D i j)

lemma missing (i j : ℕ) : 1 - (grid i j).1 - (grid i j).2 = 1 / D i j := by
  dsimp [grid]
  field_simp [(Dpos i j).ne']
  unfold D
  ring

lemma recover_left (i j : ℕ) : (grid i j).1 / (1 - (grid i j).1 - (grid i j).2) = E i := by
  rw [missing]
  dsimp [grid]
  field_simp [(Dpos i j).ne']

lemma recover_right (i j : ℕ) : (grid i j).2 / (1 - (grid i j).1 - (grid i j).2) = E j := by
  rw [missing]
  dsimp [grid]
  field_simp [(Dpos i j).ne']

lemma E_inj : Function.Injective E :=
  pow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num)

def point (m : ℕ) (ij : Fin m × Fin m) : Plane := grid ij.1.val ij.2.val

lemma point_inj (m : ℕ) : Function.Injective (point m) := by
  intro i j h
  change grid i.1.val i.2.val = grid j.1.val j.2.val at h
  apply Prod.ext
  · apply Fin.ext
    apply E_inj
    simpa only [recover_left] using congrArg (fun p : Plane => p.1 / (1 - p.1 - p.2)) h
  · apply Fin.ext
    apply E_inj
    simpa only [recover_right] using congrArg (fun p : Plane => p.2 / (1 - p.1 - p.2)) h

def through (p d : Plane) : Line := AffineSubspace.mk' p (ℝ ∙ d)

lemma through_center (p d : Plane) : p ∈ through p d :=
  AffineSubspace.self_mem_mk' p _

lemma through_dim (p d : Plane) (hd : d ≠ 0) :
    Module.finrank ℝ (through p d).direction = 1 := by
  rw [through, AffineSubspace.direction_mk', finrank_span_singleton hd]

lemma through_move (p d : Plane) (t : ℝ) : t • d + p ∈ through p d := by
  apply AffineSubspace.vadd_mem_mk'
  exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton d))

def da (j : ℕ) : Plane := (-(1+E j), E j)
def db (i : ℕ) : Plane := (E i, -(1+E i))
def dc (m r : ℕ) : Plane := (E m, E r)

lemma da_ne (j : ℕ) : da j ≠ 0 := by
  intro h
  have hp : E j = 0 := congrArg Prod.snd h
  exact (Epos j).ne' hp
lemma db_ne (i : ℕ) : db i ≠ 0 := by
  intro h
  have hp : E i = 0 := congrArg Prod.fst h
  exact (Epos i).ne' hp
lemma dc_ne (m r : ℕ) : dc m r ≠ 0 := by
  intro h
  have hp : E m = 0 := congrArg Prod.fst h
  exact (Epos m).ne' hp

lemma grid_on_a (i j : ℕ) : grid i j ∈ through a (da j) := by
  have h : (1 / D i j) • da j + a = grid i j := by
    apply Prod.ext
    · change (1/D i j) * (-(1+E j)) + 1 = E i / D i j
      field_simp [(Dpos i j).ne']
      unfold D
      ring
    · change (1/D i j) * E j + 0 = E j / D i j
      ring
  rw [← h]
  exact through_move _ _ _

lemma grid_on_b (i j : ℕ) : grid i j ∈ through b (db i) := by
  have h : (1 / D i j) • db i + b = grid i j := by
    apply Prod.ext
    · change (1/D i j) * E i + 0 = E i / D i j
      ring
    · change (1/D i j) * (-(1+E i)) + 1 = E j / D i j
      field_simp [(Dpos i j).ne']
      unfold D
      ring
  rw [← h]
  exact through_move _ _ _

lemma same_radial (m i j : ℕ) (hi : i < m) :
    E i * E (m+j-i) = E m * E j := by
  unfold E
  rw [← pow_add, ← pow_add]
  congr 1
  omega

lemma grid_on_o (m i j : ℕ) (hi : i < m) :
    grid i j ∈ through o (dc m (m+j-i)) := by
  have h : (E i / (D i j * E m)) • dc m (m+j-i) + o = grid i j := by
    apply Prod.ext
    · change E i / (D i j * E m) * E m + 0 = E i / D i j
      rw [add_zero]
      field_simp [(Dpos i j).ne', (Epos m).ne']
    · change E i / (D i j * E m) * E (m+j-i) + 0 = E j / D i j
      rw [add_zero, div_mul_eq_mul_div₀, same_radial m i j hi]
      field_simp [(Dpos i j).ne', (Epos m).ne']
  rw [← h]
  exact through_move _ _ _

lemma centers_noncollinear : ¬ Collinear ℝ ({a,b,o} : Set Plane) := by
  intro h
  have ho : o ∈ ({a,b,o} : Set Plane) := by simp
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem ho).mp h
  obtain ⟨s, hs⟩ := hv a (by simp)
  obtain ⟨t, ht⟩ := hv b (by simp)
  have sx : 1 = s * v.1 + 0 := congrArg Prod.fst hs
  have sy : 0 = s * v.2 + 0 := congrArg Prod.snd hs
  have ty : 1 = t * v.2 + 0 := congrArg Prod.snd ht
  have hs0 : s ≠ 0 := by intro he; simp [he] at sx
  have hv0 : v.2 = 0 := (mul_eq_zero.mp (by simpa using sy.symm)).resolve_left hs0
  simp [hv0] at ty

noncomputable def PA (m : ℕ) : Finset Line := by
  classical
  exact (Finset.range m).image (fun j => through a (da j))
noncomputable def PB (m : ℕ) : Finset Line := by
  classical
  exact (Finset.range m).image (fun i => through b (db i))
noncomputable def PO (m : ℕ) : Finset Line := by
  classical
  exact (Finset.range (2*m)).image (fun r => through o (dc m r))

lemma pencil_good {M n : ℕ} {p : Plane} {d : ℕ → Plane}
    (h : M ≤ n) (hd : ∀ i, d i ≠ 0) :
    (letI := Classical.decEq Line
     let L := (Finset.range M).image (fun i => through p (d i))
     L.card ≤ n ∧ ∀ l ∈ L, Module.finrank ℝ l.direction = 1 ∧ p ∈ l) := by
  classical
  change ((Finset.range M).image (fun i => through p (d i))).card ≤ n ∧ _
  constructor
  · calc
      _ ≤ (Finset.range M).card := Finset.card_image_le
      _ = M := Finset.card_range M
      _ ≤ n := h
  · intro l hl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨through_dim p (d i) (hd i), through_center p (d i)⟩

def center (m : ℕ) (u : Fin (9*(2*m))) : Plane :=
  if u.val = 0 then a else if u.val = 1 then b else o

def pencil (m : ℕ) (u : Fin (9*(2*m))) : Finset Line :=
  if u.val = 0 then PA m else if u.val = 1 then PB m else PO m

lemma family_centers (m : ℕ) (hm : 0 < m) :
    Set.range (center m) = ({a,b,o} : Set Plane) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [center,h0,h1]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨⟨0,by omega⟩, by simp [center]⟩
    · exact ⟨⟨1,by omega⟩, by simp [center]⟩
    · exact ⟨⟨2,by omega⟩, by simp [center]⟩

lemma family_repeats (m : ℕ) (hm : 0 < m) : ¬ Function.Injective (center m) := by
  intro h
  let u : Fin (9*(2*m)) := ⟨2,by omega⟩
  let v : Fin (9*(2*m)) := ⟨3,by omega⟩
  have he : center m u = center m v := by simp [center,u,v]
  have hv : u.val = v.val := congrArg Fin.val (h he)
  norm_num [u,v] at hv

lemma family_good (m : ℕ) (u : Fin (9*(2*m))) :
    (pencil m u).card ≤ 2*m ∧
      ∀ l ∈ pencil m u, Module.finrank ℝ l.direction = 1 ∧ center m u ∈ l := by
  by_cases h0 : u.val = 0
  · simpa only [pencil,center,h0,if_true,PA] using
      pencil_good (M:=m) (n:=2*m) (p:=a) (d:=da) (by omega) da_ne
  by_cases h1 : u.val = 1
  · simpa [pencil,center,h0,h1,PB] using
      pencil_good (M:=m) (n:=2*m) (p:=b) (d:=db) (by omega) db_ne
  · simpa only [pencil,center,h0,h1,if_false,PO] using
      pencil_good (M:=2*m) (n:=2*m) (p:=o) (d:=dc m) le_rfl (dc_ne m)

lemma family_covers (m : ℕ) (ij : Fin m × Fin m) (u : Fin (9*(2*m))) :
    ∃ l ∈ pencil m u, point m ij ∈ l := by
  classical
  have hi := ij.1.isLt
  have hj := ij.2.isLt
  by_cases h0 : u.val = 0
  · refine ⟨through a (da ij.2.val), ?_, grid_on_a _ _⟩
    simp only [pencil,h0,if_true,PA]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hj, rfl⟩
  by_cases h1 : u.val = 1
  · refine ⟨through b (db ij.1.val), ?_, grid_on_b _ _⟩
    simp only [pencil,h1,if_true,PB]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hi, rfl⟩
  · refine ⟨through o (dc m (m+ij.2.val-ij.1.val)), ?_, grid_on_o _ _ _ hi⟩
    simp only [pencil,h0,h1,if_false,PO]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩

def common (m : ℕ) : Set Plane := {x | ∀ u, ∃ l ∈ pencil m u, x ∈ l}

theorem lower_bound (m : ℕ) : ((m*m : ℕ) : ℕ∞) ≤ (common m).encard := by
  have hs : Set.range (point m) ⊆ common m := by
    rintro _ ⟨ij,rfl⟩
    exact family_covers m ij
  have h := (point_inj m).encard_range
  simpa using h.trans (Set.encard_le_encard hs)

/-- For every proposed linear constant, an actual indexed family of
9*n pencils with noncollinear but repeated centers violates the bound. -/
theorem no_uniform_linear_bound_if_centers_may_repeat (K : ℕ) :
    ∃ (n : ℕ) (p : Fin (9*n) → Plane) (L : Fin (9*n) → Finset Line),
      0 < n ∧ ¬ Collinear ℝ (Set.range p) ∧
      (∀ i, (L i).card ≤ n ∧ ∀ l ∈ L i, Module.finrank ℝ l.direction = 1 ∧ p i ∈ l) ∧
      ((K*n : ℕ) : ℕ∞) < {x : Plane | ∀ i, ∃ l ∈ L i, x ∈ l}.encard := by
  let m := 2*K+1
  have hm : 0 < m := by dsimp [m]; omega
  refine ⟨2*m, center m, pencil m, by omega, ?_, family_good m, ?_⟩
  · rw [family_centers m hm]
    exact centers_noncollinear
  · have hh : K*(2*m) < m*m := by
      calc
        K*(2*m) = (2*K)*m := by ring
        _ < m*m := Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega) hm
    exact (show ((K*(2*m) : ℕ) : ℕ∞) < ((m*m : ℕ) : ℕ∞) by exact_mod_cast hh).trans_le (lower_bound m)

#print axioms family_repeats
#print axioms no_uniform_linear_bound_if_centers_may_repeat
end
end RepeatedCenters
