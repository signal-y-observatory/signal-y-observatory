import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace HexagonShortCertificate
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
/-- Ten original determinants based at vertex zero. All other
oriented triangle determinants are their exact linear combinations. -/
def edgeDet (x : Fin 10 → ℝ) (i j : Fin 6) : ℝ :=
  match i.val,j.val with
  | 1,2 => x 0
  | 2,1 => -x 0
  | 1,3 => x 1
  | 3,1 => -x 1
  | 1,4 => x 2
  | 4,1 => -x 2
  | 1,5 => x 3
  | 5,1 => -x 3
  | 2,3 => x 4
  | 3,2 => -x 4
  | 2,4 => x 5
  | 4,2 => -x 5
  | 2,5 => x 6
  | 5,2 => -x 6
  | 3,4 => x 7
  | 4,3 => -x 7
  | 3,5 => x 8
  | 5,3 => -x 8
  | 4,5 => x 9
  | 5,4 => -x 9
  | _,_ => 0

def areaCoord (x : Fin 10 → ℝ) (i j k : Fin 6) : ℝ :=
  edgeDet x i j+edgeDet x j k+edgeDet x k i

def Gate (x : Fin 10 → ℝ) (i p q : Fin 6) : Prop :=
  ∀ a : Fin 6, a=i ∨ a=i+1 → ∀ z : Fin 6,
    0≤areaCoord x a p q-(areaCoord x a z p+areaCoord x a z q) ∧
    0≤areaCoord x a p q+(areaCoord x a z p+areaCoord x a z q)

def Choice (x : Fin 10 → ℝ) (i : Fin 6) : Prop :=
  Gate x i (i+2) (i+4) ∨ Gate x i (i+2) (i+5) ∨ Gate x i (i+3) (i+5)

/-- These five rank-two identities are exactly the Plücker relations
on the five displacement vectors from vertex zero. -/
def plucker0 (x : Fin 10 → ℝ) : ℝ := x 5 * x 1 - x 2 * x 4 - x 0 * x 7
def plucker1 (x : Fin 10 → ℝ) : ℝ := x 6 * x 1 - x 3 * x 4 - x 0 * x 8
def plucker2 (x : Fin 10 → ℝ) : ℝ := x 6 * x 2 - x 3 * x 5 - x 0 * x 9
def plucker3 (x : Fin 10 → ℝ) : ℝ := x 8 * x 2 - x 3 * x 7 - x 1 * x 9
def plucker4 (x : Fin 10 → ℝ) : ℝ := x 8 * x 5 - x 6 * x 7 - x 4 * x 9



theorem close_0000 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 5)
    (hG2 : Gate x 2 4 0)
    (hG3 : Gate x 3 5 1)
    : False := by
  have g0 : 0 ≤ ((-2) * x 2 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 1 (Or.inr rfl) 5).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + ((x 3 + (-x 6) + (-x 0)) + (x 3 + (-x 9) + (-x 2)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) := by
    have hh := (hG1 2 (Or.inr rfl) 1).2
    change 0 ≤ ((x 4 + x 8 + (-x 6)) + (((-x 0) + x 1 + (-x 4)) + ((-x 0) + x 3 + (-x 6)))) at hh
    linarith only [hh]
  have g3 : 0 ≤ ((-2) * x 0 + x 2) := by
    have hh := (hG2 2 (Or.inl rfl) 1).2
    change 0 ≤ ((x 5 + (0:ℝ) + (0:ℝ)) + (((-x 0) + x 2 + (-x 5)) + ((-x 0) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g4 : 0 ≤ ((2) * x 7 + (-2) * x 8 + x 9) := by
    have hh := (hG2 3 (Or.inr rfl) 5).1
    change 0 ≤ ((x 7 + (0:ℝ) + (0:ℝ)) - ((x 8 + (-x 9) + (-x 7)) + (x 8 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g5 : 0 ≤ ((-1) * x 3 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 0).1
    change 0 ≤ ((x 9 + (-x 3) + x 2) - (((0:ℝ) + (0:ℝ) + (-x 9)) + ((0:ℝ) + (0:ℝ) + x 2))) at hh
    linarith only [hh]
  have g6 : 0 ≤ ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-2) * x 5 + x 6) := by
    have hh := (hG3 4 (Or.inr rfl) 2).2
    change 0 ≤ ((x 9 + (-x 3) + x 2) + (((-x 5) + x 6 + (-x 9)) + ((-x 5) + (-x 0) + x 2))) at hh
    linarith only [hh]
  have g7 : 0 ≤ ((-1) * x 1 + (2) * x 2 + (-1) * x 3 + (-2) * x 7 + x 8) := by
    have hh := (hG3 4 (Or.inr rfl) 3).2
    change 0 ≤ ((x 9 + (-x 3) + x 2) + (((-x 7) + x 8 + (-x 9)) + ((-x 7) + (-x 1) + x 2))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (7/23:ℝ) * ((-2) * x 2 + x 5) + (3/23:ℝ) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) + (1/23:ℝ) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) + (8/23:ℝ) * ((-2) * x 0 + x 2) + (1/23:ℝ) * ((2) * x 7 + (-2) * x 8 + x 9) + (1/23:ℝ) * ((-1) * x 3 + (2) * x 9) + (5/23:ℝ) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-2) * x 5 + x 6) + (1/23:ℝ) * ((-1) * x 1 + (2) * x 2 + (-1) * x 3 + (-2) * x 7 + x 8) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (7/23:ℝ)) g0)) (mul_nonneg (by norm_num : 0 ≤ (3/23:ℝ)) g1)) (mul_nonneg (by norm_num : 0 ≤ (1/23:ℝ)) g2)) (mul_nonneg (by norm_num : 0 ≤ (8/23:ℝ)) g3)) (mul_nonneg (by norm_num : 0 ≤ (1/23:ℝ)) g4)) (mul_nonneg (by norm_num : 0 ≤ (1/23:ℝ)) g5)) (mul_nonneg (by norm_num : 0 ≤ (5/23:ℝ)) g6)) (mul_nonneg (by norm_num : 0 ≤ (1/23:ℝ)) g7)
  have he : (7/23:ℝ) * ((-2) * x 2 + x 5) + (3/23:ℝ) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) + (1/23:ℝ) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) + (8/23:ℝ) * ((-2) * x 0 + x 2) + (1/23:ℝ) * ((2) * x 7 + (-2) * x 8 + x 9) + (1/23:ℝ) * ((-1) * x 3 + (2) * x 9) + (5/23:ℝ) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-2) * x 5 + x 6) + (1/23:ℝ) * ((-1) * x 1 + (2) * x 2 + (-1) * x 3 + (-2) * x 7 + x 8) = -(x 0) := by
    ring
  rw [he] at hsum
  have hp := hpos 0 1 2 (by decide) (by decide)
  change 0 < ((0:ℝ) + x 0 + (0:ℝ)) at hp
  linarith only [hsum,hp]

theorem close_0001 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (_hP0 : plucker0 x=0) (hP1 : plucker1 x=0) (hP2 : plucker2 x=0)
    (_hP3 : plucker3 x=0) (hP4 : plucker4 x=0)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 5)
    (hG2 : Gate x 2 4 0)
    (hG3 : Gate x 3 5 2)
    : False := by
  have g0 : 0 ≤ (x 0 + x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((-2) * x 1 + x 2) := by
    have hh := (hG2 3 (Or.inr rfl) 1).2
    change 0 ≤ ((x 7 + (0:ℝ) + (0:ℝ)) + (((-x 1) + x 2 + (-x 7)) + ((-x 1) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((2) * x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 2).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + (0:ℝ) + (0:ℝ)) + ((0:ℝ) + x 5 + (0:ℝ)))) at hh
    linarith only [hh]
  have g3 : 0 ≤ ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 1 (Or.inr rfl) 5).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + ((x 3 + (-x 6) + (-x 0)) + (x 3 + (-x 9) + (-x 2)))) at hh
    linarith only [hh]
  have g4 : 0 ≤ (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) := by
    have hh := (hG3 3 (Or.inl rfl) 4).1
    change 0 ≤ ((x 8 + (-x 6) + x 4) - ((x 7 + x 9 + (-x 8)) + (x 7 + (-x 5) + x 4))) at hh
    linarith only [hh]
  have g5 : 0 ≤ (x 5 + x 6 + x 9) := by
    have hh := (hG0 0 (Or.inl rfl) 5).1
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) - (((0:ℝ) + (-x 6) + (0:ℝ)) + ((0:ℝ) + (-x 9) + (0:ℝ)))) at hh
    linarith only [hh]
  have g6 : 0 ≤ (x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 0 (Or.inl rfl) 5).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + (-x 6) + (0:ℝ)) + ((0:ℝ) + (-x 9) + (0:ℝ)))) at hh
    linarith only [hh]
  have g7 : 0 ≤ ((-2) * x 2 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g8 : 0 ≤ ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) := by
    have hh := (hG1 1 (Or.inl rfl) 2).1
    change 0 ≤ ((x 1 + x 8 + (-x 3)) - ((x 0 + x 4 + (-x 1)) + (x 0 + x 6 + (-x 3)))) at hh
    linarith only [hh]
  have g9 : 0 ≤ ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) := by
    have hh := (hG1 2 (Or.inr rfl) 1).2
    change 0 ≤ ((x 4 + x 8 + (-x 6)) + (((-x 0) + x 1 + (-x 4)) + ((-x 0) + x 3 + (-x 6)))) at hh
    linarith only [hh]
  have g10 : 0 ≤ ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) := by
    have hh := (hG1 2 (Or.inr rfl) 4).1
    change 0 ≤ ((x 4 + x 8 + (-x 6)) - ((x 5 + (-x 7) + (-x 4)) + (x 5 + x 9 + (-x 6)))) at hh
    linarith only [hh]
  have g11 : 0 ≤ ((-1) * x 6 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 0).1
    change 0 ≤ ((x 9 + (-x 6) + x 5) - (((0:ℝ) + (0:ℝ) + (-x 9)) + ((0:ℝ) + (0:ℝ) + x 5))) at hh
    linarith only [hh]
  have g12 : 0 ≤ ((2) * x 0 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).1
    change 0 ≤ ((x 0 + x 5 + (-x 2)) - (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g13 : 0 ≤ ((-2) * x 0 + x 2) := by
    have hh := (hG2 2 (Or.inl rfl) 1).2
    change 0 ≤ ((x 5 + (0:ℝ) + (0:ℝ)) + (((-x 0) + x 2 + (-x 5)) + ((-x 0) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g14 : 0 ≤ ((2) * x 6 + (-1) * x 9) := by
    have hh := (hG2 2 (Or.inl rfl) 5).2
    change 0 ≤ ((x 5 + (0:ℝ) + (0:ℝ)) + ((x 6 + (-x 9) + (-x 5)) + (x 6 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g15 : 0 ≤ ((-2) * x 4 + x 5) := by
    have hh := (hG2 3 (Or.inr rfl) 2).2
    change 0 ≤ ((x 7 + (0:ℝ) + (0:ℝ)) + (((-x 4) + x 5 + (-x 7)) + ((-x 4) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g16 : 0 ≤ (x 0) := by
    have hh := (hpos 0 1 2 (by decide) (by decide)).le
    change 0 ≤ ((0:ℝ) + x 0 + (0:ℝ)) at hh
    linarith only [hh]
  have g17 : 0 ≤ ((2) * x 5 + (-2) * x 6 + x 9) := by
    have hh := (hG2 2 (Or.inl rfl) 5).1
    change 0 ≤ ((x 5 + (0:ℝ) + (0:ℝ)) - ((x 6 + (-x 9) + (-x 5)) + (x 6 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g18 : 0 ≤ ((-2) * x 6 + x 8) := by
    have hh := (hG1 2 (Or.inr rfl) 0).2
    change 0 ≤ ((x 4 + x 8 + (-x 6)) + (((0:ℝ) + (0:ℝ) + (-x 4)) + ((0:ℝ) + (0:ℝ) + (-x 6)))) at hh
    linarith only [hh]
  have g19 : 0 ≤ ((2) * x 7) := by
    have hh := (hG2 3 (Or.inr rfl) 0).1
    change 0 ≤ ((x 7 + (0:ℝ) + (0:ℝ)) - (((0:ℝ) + (0:ℝ) + (-x 7)) + ((0:ℝ) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g20 : 0 ≤ ((2) * x 1 + (-1) * x 2 + (2) * x 7) := by
    have hh := (hG2 3 (Or.inr rfl) 1).1
    change 0 ≤ ((x 7 + (0:ℝ) + (0:ℝ)) - (((-x 1) + x 2 + (-x 7)) + ((-x 1) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g21 : 0 ≤ ((2) * x 7 + (-2) * x 8 + x 9) := by
    have hh := (hG2 3 (Or.inr rfl) 5).1
    change 0 ≤ ((x 7 + (0:ℝ) + (0:ℝ)) - ((x 8 + (-x 9) + (-x 7)) + (x 8 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g22 : 0 ≤ (x 4 + (-1) * x 6 + (2) * x 7 + (-1) * x 8 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 3).1
    change 0 ≤ ((x 9 + (-x 6) + x 5) - (((-x 7) + x 8 + (-x 9)) + ((-x 7) + (-x 4) + x 5))) at hh
    linarith only [hh]
  have g23 : 0 ≤ ((2) * x 4 + (-1) * x 6) := by
    have hh := (hG3 3 (Or.inl rfl) 0).2
    change 0 ≤ ((x 8 + (-x 6) + x 4) + (((0:ℝ) + (0:ℝ) + (-x 8)) + ((0:ℝ) + (0:ℝ) + x 4))) at hh
    linarith only [hh]
  have g24 : 0 ≤ ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8) := by
    have hh := (hG3 4 (Or.inr rfl) 3).2
    change 0 ≤ ((x 9 + (-x 6) + x 5) + (((-x 7) + x 8 + (-x 9)) + ((-x 7) + (-x 4) + x 5))) at hh
    linarith only [hh]
  have g25 : 0 ≤ ((2) * x 0 + (-1) * x 2 + (2) * x 5) := by
    have hh := (hG2 2 (Or.inl rfl) 1).1
    change 0 ≤ ((x 5 + (0:ℝ) + (0:ℝ)) - (((-x 0) + x 2 + (-x 5)) + ((-x 0) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g26 : 0 ≤ ((2) * x 8 + (-1) * x 9) := by
    have hh := (hG2 3 (Or.inr rfl) 5).2
    change 0 ≤ ((x 7 + (0:ℝ) + (0:ℝ)) + ((x 8 + (-x 9) + (-x 7)) + (x 8 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g27 : 0 ≤ ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 1).1
    change 0 ≤ ((x 9 + (-x 6) + x 5) - (((-x 2) + x 3 + (-x 9)) + ((-x 2) + x 0 + x 5))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (739/44714:ℝ) * ((x 0 + x 2 + x 5) * ((-2) * x 1 + x 2)) + (2119/357712:ℝ) * (((2) * x 5) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (384091/51510528:ℝ) * (((2) * x 5) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (49/22357:ℝ) * ((x 5 + x 6 + x 9) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (419333/25755264:ℝ) * ((x 5 + x 6 + x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (49/44714:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 2 + x 5)) + (1727/268284:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8)) + (98/22357:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8)) + (140543/6438816:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9)) + (335/178856:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-1) * x 6 + (2) * x 9)) + (7069/178856:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 2 + x 5)) + (2413/89428:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8)) + (2573/44714:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + x 2)) + (49/22357:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 1 + x 2)) + (245/178856:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 6 + (-1) * x 9)) + (2413/89428:ℝ) * (((-2) * x 2 + x 5) * ((-2) * x 4 + x 5)) + (3822/22357:ℝ) * (((-2) * x 2 + x 5) * (x 0)) + (542/67071:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) * ((2) * x 5 + (-2) * x 6 + x 9)) + (115/536568:ℝ) * (((-2) * x 6 + x 8) * ((-2) * x 6 + x 8)) + (3367/357712:ℝ) * (((-2) * x 6 + x 8) * ((2) * x 7)) + (49/44714:ℝ) * (((-2) * x 6 + x 8) * ((2) * x 1 + (-1) * x 2 + (2) * x 7)) + (1895/536568:ℝ) * (((-2) * x 6 + x 8) * ((2) * x 7 + (-2) * x 8 + x 9)) + (6577/2146272:ℝ) * (((-2) * x 6 + x 8) * (x 4 + (-1) * x 6 + (2) * x 7 + (-1) * x 8 + (2) * x 9)) + (35279/6438816:ℝ) * (((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) * ((2) * x 5 + (-2) * x 6 + x 9)) + (40753/4292544:ℝ) * (((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) * ((2) * x 7 + (-2) * x 8 + x 9)) + (32571/2861696:ℝ) * (((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) * ((2) * x 4 + (-1) * x 6)) + (52145/4292544:ℝ) * (((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (739/44714:ℝ) * (((2) * x 0 + (-1) * x 2 + (2) * x 5) * ((-2) * x 1 + x 2)) + (7399/22357:ℝ) * (((-2) * x 0 + x 2) * (x 0)) + (575701/51510528:ℝ) * (((2) * x 6 + (-1) * x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (1039/2861696:ℝ) * (((2) * x 6 + (-1) * x 9) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (49/89428:ℝ) * (((-2) * x 1 + x 2) * ((2) * x 8 + (-1) * x 9)) + (356/67071:ℝ) * (((-2) * x 4 + x 5) * ((2) * x 4 + (-1) * x 6)) + (2889/178856:ℝ) * (((-2) * x 4 + x 5) * ((-1) * x 6 + (2) * x 9)) + (2413/89428:ℝ) * (((-2) * x 4 + x 5) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) + (16377/5723392:ℝ) * (((2) * x 8 + (-1) * x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (89/67071:ℝ) * ((x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (739/44714:ℝ)) (mul_nonneg g0 g1))) (mul_nonneg (by norm_num : 0 ≤ (2119/357712:ℝ)) (mul_nonneg g2 g3))) (mul_nonneg (by norm_num : 0 ≤ (384091/51510528:ℝ)) (mul_nonneg g2 g4))) (mul_nonneg (by norm_num : 0 ≤ (49/22357:ℝ)) (mul_nonneg g5 g3))) (mul_nonneg (by norm_num : 0 ≤ (419333/25755264:ℝ)) (mul_nonneg g5 g4))) (mul_nonneg (by norm_num : 0 ≤ (49/44714:ℝ)) (mul_nonneg g6 g7))) (mul_nonneg (by norm_num : 0 ≤ (1727/268284:ℝ)) (mul_nonneg g6 g8))) (mul_nonneg (by norm_num : 0 ≤ (98/22357:ℝ)) (mul_nonneg g6 g9))) (mul_nonneg (by norm_num : 0 ≤ (140543/6438816:ℝ)) (mul_nonneg g6 g10))) (mul_nonneg (by norm_num : 0 ≤ (335/178856:ℝ)) (mul_nonneg g6 g11))) (mul_nonneg (by norm_num : 0 ≤ (7069/178856:ℝ)) (mul_nonneg g12 g7))) (mul_nonneg (by norm_num : 0 ≤ (2413/89428:ℝ)) (mul_nonneg g12 g8))) (mul_nonneg (by norm_num : 0 ≤ (2573/44714:ℝ)) (mul_nonneg g12 g13))) (mul_nonneg (by norm_num : 0 ≤ (49/22357:ℝ)) (mul_nonneg g12 g1))) (mul_nonneg (by norm_num : 0 ≤ (245/178856:ℝ)) (mul_nonneg g7 g14))) (mul_nonneg (by norm_num : 0 ≤ (2413/89428:ℝ)) (mul_nonneg g7 g15))) (mul_nonneg (by norm_num : 0 ≤ (3822/22357:ℝ)) (mul_nonneg g7 g16))) (mul_nonneg (by norm_num : 0 ≤ (542/67071:ℝ)) (mul_nonneg g8 g17))) (mul_nonneg (by norm_num : 0 ≤ (115/536568:ℝ)) (mul_nonneg g18 g18))) (mul_nonneg (by norm_num : 0 ≤ (3367/357712:ℝ)) (mul_nonneg g18 g19))) (mul_nonneg (by norm_num : 0 ≤ (49/44714:ℝ)) (mul_nonneg g18 g20))) (mul_nonneg (by norm_num : 0 ≤ (1895/536568:ℝ)) (mul_nonneg g18 g21))) (mul_nonneg (by norm_num : 0 ≤ (6577/2146272:ℝ)) (mul_nonneg g18 g22))) (mul_nonneg (by norm_num : 0 ≤ (35279/6438816:ℝ)) (mul_nonneg g10 g17))) (mul_nonneg (by norm_num : 0 ≤ (40753/4292544:ℝ)) (mul_nonneg g10 g21))) (mul_nonneg (by norm_num : 0 ≤ (32571/2861696:ℝ)) (mul_nonneg g10 g23))) (mul_nonneg (by norm_num : 0 ≤ (52145/4292544:ℝ)) (mul_nonneg g10 g24))) (mul_nonneg (by norm_num : 0 ≤ (739/44714:ℝ)) (mul_nonneg g25 g1))) (mul_nonneg (by norm_num : 0 ≤ (7399/22357:ℝ)) (mul_nonneg g13 g16))) (mul_nonneg (by norm_num : 0 ≤ (575701/51510528:ℝ)) (mul_nonneg g14 g4))) (mul_nonneg (by norm_num : 0 ≤ (1039/2861696:ℝ)) (mul_nonneg g14 g24))) (mul_nonneg (by norm_num : 0 ≤ (49/89428:ℝ)) (mul_nonneg g1 g26))) (mul_nonneg (by norm_num : 0 ≤ (356/67071:ℝ)) (mul_nonneg g15 g23))) (mul_nonneg (by norm_num : 0 ≤ (2889/178856:ℝ)) (mul_nonneg g15 g11))) (mul_nonneg (by norm_num : 0 ≤ (2413/89428:ℝ)) (mul_nonneg g15 g27))) (mul_nonneg (by norm_num : 0 ≤ (16377/5723392:ℝ)) (mul_nonneg g26 g4))) (mul_nonneg (by norm_num : 0 ≤ (89/67071:ℝ)) (mul_nonneg g4 g4))
  have he : (739/44714:ℝ) * ((x 0 + x 2 + x 5) * ((-2) * x 1 + x 2)) + (2119/357712:ℝ) * (((2) * x 5) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (384091/51510528:ℝ) * (((2) * x 5) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (49/22357:ℝ) * ((x 5 + x 6 + x 9) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (419333/25755264:ℝ) * ((x 5 + x 6 + x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (49/44714:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 2 + x 5)) + (1727/268284:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8)) + (98/22357:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8)) + (140543/6438816:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9)) + (335/178856:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-1) * x 6 + (2) * x 9)) + (7069/178856:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 2 + x 5)) + (2413/89428:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8)) + (2573/44714:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + x 2)) + (49/22357:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 1 + x 2)) + (245/178856:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 6 + (-1) * x 9)) + (2413/89428:ℝ) * (((-2) * x 2 + x 5) * ((-2) * x 4 + x 5)) + (3822/22357:ℝ) * (((-2) * x 2 + x 5) * (x 0)) + (542/67071:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) * ((2) * x 5 + (-2) * x 6 + x 9)) + (115/536568:ℝ) * (((-2) * x 6 + x 8) * ((-2) * x 6 + x 8)) + (3367/357712:ℝ) * (((-2) * x 6 + x 8) * ((2) * x 7)) + (49/44714:ℝ) * (((-2) * x 6 + x 8) * ((2) * x 1 + (-1) * x 2 + (2) * x 7)) + (1895/536568:ℝ) * (((-2) * x 6 + x 8) * ((2) * x 7 + (-2) * x 8 + x 9)) + (6577/2146272:ℝ) * (((-2) * x 6 + x 8) * (x 4 + (-1) * x 6 + (2) * x 7 + (-1) * x 8 + (2) * x 9)) + (35279/6438816:ℝ) * (((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) * ((2) * x 5 + (-2) * x 6 + x 9)) + (40753/4292544:ℝ) * (((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) * ((2) * x 7 + (-2) * x 8 + x 9)) + (32571/2861696:ℝ) * (((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) * ((2) * x 4 + (-1) * x 6)) + (52145/4292544:ℝ) * (((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (739/44714:ℝ) * (((2) * x 0 + (-1) * x 2 + (2) * x 5) * ((-2) * x 1 + x 2)) + (7399/22357:ℝ) * (((-2) * x 0 + x 2) * (x 0)) + (575701/51510528:ℝ) * (((2) * x 6 + (-1) * x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (1039/2861696:ℝ) * (((2) * x 6 + (-1) * x 9) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (49/89428:ℝ) * (((-2) * x 1 + x 2) * ((2) * x 8 + (-1) * x 9)) + (356/67071:ℝ) * (((-2) * x 4 + x 5) * ((2) * x 4 + (-1) * x 6)) + (2889/178856:ℝ) * (((-2) * x 4 + x 5) * ((-1) * x 6 + (2) * x 9)) + (2413/89428:ℝ) * (((-2) * x 4 + x 5) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) + (16377/5723392:ℝ) * (((2) * x 8 + (-1) * x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (89/67071:ℝ) * ((x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (2413/44714:ℝ) * plucker1 x + (245/44714:ℝ) * plucker2 x + (-1701103/8585088:ℝ) * plucker4 x = -(x 0 * x 0) := by
    unfold plucker1 plucker2 plucker4
    ring
  rw [hP1, hP2, hP4] at he
  simp only [mul_zero,add_zero] at he
  rw [he] at hsum
  have hp : 0 < x 0 := by
    have hh := hpos 0 1 2 (by decide) (by decide)
    change 0 < (0:ℝ) + x 0 + 0 at hh
    linarith only [hh]
  nlinarith only [hsum,sq_pos_of_pos hp]

theorem close_0002 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 5)
    (hG2 : Gate x 2 4 0)
    (hG3 : Gate x 3 0 2)
    : False := by
  have g0 : 0 ≤ ((-2) * x 2 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) := by
    have hh := (hG1 1 (Or.inl rfl) 2).1
    change 0 ≤ ((x 1 + x 8 + (-x 3)) - ((x 0 + x 4 + (-x 1)) + (x 0 + x 6 + (-x 3)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) := by
    have hh := (hG1 2 (Or.inr rfl) 4).1
    change 0 ≤ ((x 4 + x 8 + (-x 6)) - ((x 5 + (-x 7) + (-x 4)) + (x 5 + x 9 + (-x 6)))) at hh
    linarith only [hh]
  have g3 : 0 ≤ ((-2) * x 0 + x 2) := by
    have hh := (hG2 2 (Or.inl rfl) 1).2
    change 0 ≤ ((x 5 + (0:ℝ) + (0:ℝ)) + (((-x 0) + x 2 + (-x 5)) + ((-x 0) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g4 : 0 ≤ ((-2) * x 1 + x 2) := by
    have hh := (hG2 3 (Or.inr rfl) 1).2
    change 0 ≤ ((x 7 + (0:ℝ) + (0:ℝ)) + (((-x 1) + x 2 + (-x 7)) + ((-x 1) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g5 : 0 ≤ (x 5 + (-2) * x 7) := by
    have hh := (hG3 3 (Or.inl rfl) 4).1
    change 0 ≤ (((0:ℝ) + (0:ℝ) + x 4) - ((x 7 + (0:ℝ) + (0:ℝ)) + (x 7 + (-x 5) + x 4))) at hh
    linarith only [hh]
  have g6 : 0 ≤ (x 6 + (-2) * x 8) := by
    have hh := (hG3 3 (Or.inl rfl) 5).1
    change 0 ≤ (((0:ℝ) + (0:ℝ) + x 4) - ((x 8 + (0:ℝ) + (0:ℝ)) + (x 8 + (-x 6) + x 4))) at hh
    linarith only [hh]
  have g7 : 0 ≤ (x 6) := by
    have hh := (hpos 0 2 5 (by decide) (by decide)).le
    change 0 ≤ ((0:ℝ) + x 6 + (0:ℝ)) at hh
    linarith only [hh]
  have g8 : 0 ≤ (x 9) := by
    have hh := (hpos 0 4 5 (by decide) (by decide)).le
    change 0 ≤ ((0:ℝ) + x 9 + (0:ℝ)) at hh
    linarith only [hh]
  have hsum : 0 ≤ (1/4:ℝ) * ((-2) * x 2 + x 5) + (1/3:ℝ) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) + (1/6:ℝ) * ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) + (1/6:ℝ) * ((-2) * x 0 + x 2) + (1/3:ℝ) * ((-2) * x 1 + x 2) + (1/12:ℝ) * (x 5 + (-2) * x 7) + (1/4:ℝ) * (x 6 + (-2) * x 8) + (1/12:ℝ) * (x 6) + (1/6:ℝ) * (x 9) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (1/4:ℝ)) g0)) (mul_nonneg (by norm_num : 0 ≤ (1/3:ℝ)) g1)) (mul_nonneg (by norm_num : 0 ≤ (1/6:ℝ)) g2)) (mul_nonneg (by norm_num : 0 ≤ (1/6:ℝ)) g3)) (mul_nonneg (by norm_num : 0 ≤ (1/3:ℝ)) g4)) (mul_nonneg (by norm_num : 0 ≤ (1/12:ℝ)) g5)) (mul_nonneg (by norm_num : 0 ≤ (1/4:ℝ)) g6)) (mul_nonneg (by norm_num : 0 ≤ (1/12:ℝ)) g7)) (mul_nonneg (by norm_num : 0 ≤ (1/6:ℝ)) g8)
  have he : (1/4:ℝ) * ((-2) * x 2 + x 5) + (1/3:ℝ) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) + (1/6:ℝ) * ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) + (1/6:ℝ) * ((-2) * x 0 + x 2) + (1/3:ℝ) * ((-2) * x 1 + x 2) + (1/12:ℝ) * (x 5 + (-2) * x 7) + (1/4:ℝ) * (x 6 + (-2) * x 8) + (1/12:ℝ) * (x 6) + (1/6:ℝ) * (x 9) = -(x 0) := by
    ring
  rw [he] at hsum
  have hp := hpos 0 1 2 (by decide) (by decide)
  change 0 < ((0:ℝ) + x 0 + (0:ℝ)) at hp
  linarith only [hsum,hp]

theorem close_0010 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 5)
    (hG2 : Gate x 2 4 1)
    (hG3 : Gate x 3 5 1)
    : False := by
  have g0 : 0 ≤ ((-1) * x 0 + (-1) * x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).1
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) - (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 1 (Or.inr rfl) 5).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + ((x 3 + (-x 6) + (-x 0)) + (x 3 + (-x 9) + (-x 2)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) := by
    have hh := (hG1 2 (Or.inr rfl) 1).2
    change 0 ≤ ((x 4 + x 8 + (-x 6)) + (((-x 0) + x 1 + (-x 4)) + ((-x 0) + x 3 + (-x 6)))) at hh
    linarith only [hh]
  have g3 : 0 ≤ ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9) := by
    have hh := (hG2 3 (Or.inr rfl) 5).1
    change 0 ≤ ((x 7 + (-x 2) + x 1) - ((x 8 + (-x 9) + (-x 7)) + (x 8 + (-x 3) + x 1))) at hh
    linarith only [hh]
  have g4 : 0 ≤ ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-2) * x 5 + x 6) := by
    have hh := (hG3 4 (Or.inr rfl) 2).2
    change 0 ≤ ((x 9 + (-x 3) + x 2) + (((-x 5) + x 6 + (-x 9)) + ((-x 5) + (-x 0) + x 2))) at hh
    linarith only [hh]
  have g5 : 0 ≤ ((-1) * x 1 + (2) * x 2 + (-1) * x 3 + (-2) * x 7 + x 8) := by
    have hh := (hG3 4 (Or.inr rfl) 3).2
    change 0 ≤ ((x 9 + (-x 3) + x 2) + (((-x 7) + x 8 + (-x 9)) + ((-x 7) + (-x 1) + x 2))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (1/2:ℝ) * ((-1) * x 0 + (-1) * x 2 + x 5) + (1/10:ℝ) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) + (1/10:ℝ) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) + (1/10:ℝ) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9) + (3/10:ℝ) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-2) * x 5 + x 6) + (1/10:ℝ) * ((-1) * x 1 + (2) * x 2 + (-1) * x 3 + (-2) * x 7 + x 8) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g0)) (mul_nonneg (by norm_num : 0 ≤ (1/10:ℝ)) g1)) (mul_nonneg (by norm_num : 0 ≤ (1/10:ℝ)) g2)) (mul_nonneg (by norm_num : 0 ≤ (1/10:ℝ)) g3)) (mul_nonneg (by norm_num : 0 ≤ (3/10:ℝ)) g4)) (mul_nonneg (by norm_num : 0 ≤ (1/10:ℝ)) g5)
  have he : (1/2:ℝ) * ((-1) * x 0 + (-1) * x 2 + x 5) + (1/10:ℝ) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) + (1/10:ℝ) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) + (1/10:ℝ) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9) + (3/10:ℝ) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-2) * x 5 + x 6) + (1/10:ℝ) * ((-1) * x 1 + (2) * x 2 + (-1) * x 3 + (-2) * x 7 + x 8) = -(x 0) := by
    ring
  rw [he] at hsum
  have hp := hpos 0 1 2 (by decide) (by decide)
  change 0 < ((0:ℝ) + x 0 + (0:ℝ)) at hp
  linarith only [hsum,hp]

theorem close_0011 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hP0 : plucker0 x=0) (hP1 : plucker1 x=0) (_hP2 : plucker2 x=0)
    (hP3 : plucker3 x=0) (hP4 : plucker4 x=0)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 5)
    (hG2 : Gate x 2 4 1)
    (hG3 : Gate x 3 5 2)
    : False := by
  have g0 : 0 ≤ ((-1) * x 0 + (-1) * x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).1
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) - (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 1 (Or.inr rfl) 5).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + ((x 3 + (-x 6) + (-x 0)) + (x 3 + (-x 9) + (-x 2)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9) := by
    have hh := (hG1 2 (Or.inr rfl) 4).1
    change 0 ≤ ((x 4 + x 8 + (-x 6)) - ((x 5 + (-x 7) + (-x 4)) + (x 5 + x 9 + (-x 6)))) at hh
    linarith only [hh]
  have g3 : 0 ≤ ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9) := by
    have hh := (hG2 2 (Or.inl rfl) 5).2
    change 0 ≤ ((x 5 + (-x 2) + x 0) + ((x 6 + (-x 9) + (-x 5)) + (x 6 + (-x 3) + x 0))) at hh
    linarith only [hh]
  have g4 : 0 ≤ ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5) := by
    have hh := (hG2 3 (Or.inr rfl) 2).2
    change 0 ≤ ((x 7 + (-x 2) + x 1) + (((-x 4) + x 5 + (-x 7)) + ((-x 4) + (-x 0) + x 1))) at hh
    linarith only [hh]
  have g5 : 0 ≤ ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9) := by
    have hh := (hG2 3 (Or.inr rfl) 5).1
    change 0 ≤ ((x 7 + (-x 2) + x 1) - ((x 8 + (-x 9) + (-x 7)) + (x 8 + (-x 3) + x 1))) at hh
    linarith only [hh]
  have g6 : 0 ≤ (x 0) := by
    have hh := (hpos 0 1 2 (by decide) (by decide)).le
    change 0 ≤ ((0:ℝ) + x 0 + (0:ℝ)) at hh
    linarith only [hh]
  have g7 : 0 ≤ (x 0 + x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g8 : 0 ≤ (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) := by
    have hh := (hG3 3 (Or.inl rfl) 4).1
    change 0 ≤ ((x 8 + (-x 6) + x 4) - ((x 7 + x 9 + (-x 8)) + (x 7 + (-x 5) + x 4))) at hh
    linarith only [hh]
  have g9 : 0 ≤ (x 4 + x 5 + (-1) * x 7) := by
    have hh := (hG0 0 (Or.inl rfl) 3).1
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) - (((0:ℝ) + (-x 4) + (0:ℝ)) + ((0:ℝ) + x 7 + (0:ℝ)))) at hh
    linarith only [hh]
  have g10 : 0 ≤ (x 5 + x 6 + x 9) := by
    have hh := (hG0 0 (Or.inl rfl) 5).1
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) - (((0:ℝ) + (-x 6) + (0:ℝ)) + ((0:ℝ) + (-x 9) + (0:ℝ)))) at hh
    linarith only [hh]
  have g11 : 0 ≤ (x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 0 (Or.inl rfl) 5).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + (-x 6) + (0:ℝ)) + ((0:ℝ) + (-x 9) + (0:ℝ)))) at hh
    linarith only [hh]
  have g12 : 0 ≤ ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) := by
    have hh := (hG1 1 (Or.inl rfl) 2).1
    change 0 ≤ ((x 1 + x 8 + (-x 3)) - ((x 0 + x 4 + (-x 1)) + (x 0 + x 6 + (-x 3)))) at hh
    linarith only [hh]
  have g13 : 0 ≤ ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) := by
    have hh := (hG1 2 (Or.inr rfl) 1).2
    change 0 ≤ ((x 4 + x 8 + (-x 6)) + (((-x 0) + x 1 + (-x 4)) + ((-x 0) + x 3 + (-x 6)))) at hh
    linarith only [hh]
  have g14 : 0 ≤ ((2) * x 0 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).1
    change 0 ≤ ((x 0 + x 5 + (-x 2)) - (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g15 : 0 ≤ ((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) := by
    have hh := (hG0 1 (Or.inr rfl) 3).1
    change 0 ≤ ((x 0 + x 5 + (-x 2)) - ((x 1 + (-x 4) + (-x 0)) + (x 1 + x 7 + (-x 2)))) at hh
    linarith only [hh]
  have g16 : 0 ≤ (x 3) := by
    have hh := (hpos 0 1 5 (by decide) (by decide)).le
    change 0 ≤ ((0:ℝ) + x 3 + (0:ℝ)) at hh
    linarith only [hh]
  have g17 : 0 ≤ (x 6) := by
    have hh := (hpos 0 2 5 (by decide) (by decide)).le
    change 0 ≤ ((0:ℝ) + x 6 + (0:ℝ)) at hh
    linarith only [hh]
  have g18 : 0 ≤ ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 1).1
    change 0 ≤ ((x 9 + (-x 6) + x 5) - (((-x 2) + x 3 + (-x 9)) + ((-x 2) + x 0 + x 5))) at hh
    linarith only [hh]
  have g19 : 0 ≤ ((2) * x 1 + x 8) := by
    have hh := (hG1 1 (Or.inl rfl) 0).1
    change 0 ≤ ((x 1 + x 8 + (-x 3)) - (((0:ℝ) + (0:ℝ) + (-x 1)) + ((0:ℝ) + (0:ℝ) + (-x 3)))) at hh
    linarith only [hh]
  have g20 : 0 ≤ ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8) := by
    have hh := (hG3 4 (Or.inr rfl) 3).2
    change 0 ≤ ((x 9 + (-x 6) + x 5) + (((-x 7) + x 8 + (-x 9)) + ((-x 7) + (-x 4) + x 5))) at hh
    linarith only [hh]
  have g21 : 0 ≤ ((-1) * x 2 + x 3 + (2) * x 5 + (-2) * x 6 + x 9) := by
    have hh := (hG2 2 (Or.inl rfl) 5).1
    change 0 ≤ ((x 5 + (-x 2) + x 0) - ((x 6 + (-x 9) + (-x 5)) + (x 6 + (-x 3) + x 0))) at hh
    linarith only [hh]
  have g22 : 0 ≤ ((2) * x 5 + (-2) * x 6 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 2).1
    change 0 ≤ ((x 9 + (-x 6) + x 5) - (((-x 5) + x 6 + (-x 9)) + ((-x 5) + (0:ℝ) + x 5))) at hh
    linarith only [hh]
  have g23 : 0 ≤ ((2) * x 2 + (-2) * x 3 + (-1) * x 7 + x 8 + x 9) := by
    have hh := (hG1 1 (Or.inl rfl) 4).2
    change 0 ≤ ((x 1 + x 8 + (-x 3)) + ((x 2 + (-x 7) + (-x 1)) + (x 2 + x 9 + (-x 3)))) at hh
    linarith only [hh]
  have g24 : 0 ≤ ((-2) * x 6 + x 8) := by
    have hh := (hG1 2 (Or.inr rfl) 0).2
    change 0 ≤ ((x 4 + x 8 + (-x 6)) + (((0:ℝ) + (0:ℝ) + (-x 4)) + ((0:ℝ) + (0:ℝ) + (-x 6)))) at hh
    linarith only [hh]
  have g25 : 0 ≤ (x 1 + (-1) * x 2 + (-2) * x 4 + (2) * x 5 + (-1) * x 7) := by
    have hh := (hG2 2 (Or.inl rfl) 3).1
    change 0 ≤ ((x 5 + (-x 2) + x 0) - ((x 4 + x 7 + (-x 5)) + (x 4 + (-x 1) + x 0))) at hh
    linarith only [hh]
  have g26 : 0 ≤ ((-1) * x 6 + (2) * x 8) := by
    have hh := (hG3 3 (Or.inl rfl) 0).1
    change 0 ≤ ((x 8 + (-x 6) + x 4) - (((0:ℝ) + (0:ℝ) + (-x 8)) + ((0:ℝ) + (0:ℝ) + x 4))) at hh
    linarith only [hh]
  have g27 : 0 ≤ (x 0 + (-1) * x 2 + (2) * x 4 + (-1) * x 5 + (2) * x 7) := by
    have hh := (hG2 3 (Or.inr rfl) 2).1
    change 0 ≤ ((x 7 + (-x 2) + x 1) - (((-x 4) + x 5 + (-x 7)) + ((-x 4) + (-x 0) + x 1))) at hh
    linarith only [hh]
  have g28 : 0 ≤ ((2) * x 5 + (-2) * x 6 + (-1) * x 7 + x 8 + x 9) := by
    have hh := (hG1 2 (Or.inr rfl) 4).2
    change 0 ≤ ((x 4 + x 8 + (-x 6)) + ((x 5 + (-x 7) + (-x 4)) + (x 5 + x 9 + (-x 6)))) at hh
    linarith only [hh]
  have g29 : 0 ≤ ((-1) * x 6 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 0).1
    change 0 ≤ ((x 9 + (-x 6) + x 5) - (((0:ℝ) + (0:ℝ) + (-x 9)) + ((0:ℝ) + (0:ℝ) + x 5))) at hh
    linarith only [hh]
  have g30 : 0 ≤ (x 4 + (-1) * x 6 + (2) * x 7 + (-1) * x 8 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 3).1
    change 0 ≤ ((x 9 + (-x 6) + x 5) - (((-x 7) + x 8 + (-x 9)) + ((-x 7) + (-x 4) + x 5))) at hh
    linarith only [hh]
  have g31 : 0 ≤ (x 0 + (-2) * x 2 + x 3 + (2) * x 5 + (-1) * x 6) := by
    have hh := (hG3 4 (Or.inr rfl) 1).2
    change 0 ≤ ((x 9 + (-x 6) + x 5) + (((-x 2) + x 3 + (-x 9)) + ((-x 2) + x 0 + x 5))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (4909/256300:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (21379/1281500:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9)) + (248997/2563000:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9)) + (8211/640750:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (219687/2563000:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (1/2:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * (x 0)) + (35059/1922250:ℝ) * ((x 0 + x 2 + x 5) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (37697/233000:ℝ) * ((x 4 + x 5 + (-1) * x 7) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (52423/1537800:ℝ) * ((x 5 + x 6 + x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (11137/58250:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8)) + (4353/116500:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8)) + (1249/29125:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8)) + (5528/320375:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * (x 3)) + (2683/640750:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * (x 6)) + (272601/2563000:ℝ) * (((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) * ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9)) + (17731/3844500:ℝ) * (((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) + (6851/116500:ℝ) * (((2) * x 1 + x 8) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (571/640750:ℝ) * (((2) * x 1 + x 8) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (115829/1281500:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) * ((-1) * x 2 + x 3 + (2) * x 5 + (-2) * x 6 + x 9)) + (8979/640750:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (1533/205040:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) * ((2) * x 5 + (-2) * x 6 + (2) * x 9)) + (116287/1922250:ℝ) * (((2) * x 2 + (-2) * x 3 + (-1) * x 7 + x 8 + x 9) * ((-2) * x 6 + x 8)) + (5986/320375:ℝ) * (((2) * x 2 + (-2) * x 3 + (-1) * x 7 + x 8 + x 9) * (x 1 + (-1) * x 2 + (-2) * x 4 + (2) * x 5 + (-1) * x 7)) + (27449/961125:ℝ) * (((2) * x 2 + (-2) * x 3 + (-1) * x 7 + x 8 + x 9) * ((-1) * x 6 + (2) * x 8)) + (20521/1281500:ℝ) * (((2) * x 2 + (-2) * x 3 + (-1) * x 7 + x 8 + x 9) * (x 3)) + (56293/961125:ℝ) * (((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) * ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9)) + (571/640750:ℝ) * (((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) * (x 0 + (-1) * x 2 + (2) * x 4 + (-1) * x 5 + (2) * x 7)) + (6396/64075:ℝ) * (((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (56321/349500:ℝ) * (((2) * x 5 + (-2) * x 6 + (-1) * x 7 + x 8 + x 9) * (x 3)) + (80191/961125:ℝ) * (((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (342487/3844500:ℝ) * (((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) + (571/1281500:ℝ) * (((-1) * x 6 + (2) * x 8) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (35059/1922250:ℝ) * ((x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) * ((-1) * x 6 + (2) * x 9)) + (6623/768900:ℝ) * ((x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) + (2993/640750:ℝ) * ((x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) * (x 4 + (-1) * x 6 + (2) * x 7 + (-1) * x 8 + (2) * x 9)) + (1249/29125:ℝ) * ((x 0 + (-2) * x 2 + x 3 + (2) * x 5 + (-1) * x 6) * (x 6)) + (5153/256300:ℝ) * (((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8) * (x 6)) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (4909/256300:ℝ)) (mul_nonneg g0 g1))) (mul_nonneg (by norm_num : 0 ≤ (21379/1281500:ℝ)) (mul_nonneg g0 g2))) (mul_nonneg (by norm_num : 0 ≤ (248997/2563000:ℝ)) (mul_nonneg g0 g3))) (mul_nonneg (by norm_num : 0 ≤ (8211/640750:ℝ)) (mul_nonneg g0 g4))) (mul_nonneg (by norm_num : 0 ≤ (219687/2563000:ℝ)) (mul_nonneg g0 g5))) (mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (mul_nonneg g0 g6))) (mul_nonneg (by norm_num : 0 ≤ (35059/1922250:ℝ)) (mul_nonneg g7 g8))) (mul_nonneg (by norm_num : 0 ≤ (37697/233000:ℝ)) (mul_nonneg g9 g1))) (mul_nonneg (by norm_num : 0 ≤ (52423/1537800:ℝ)) (mul_nonneg g10 g8))) (mul_nonneg (by norm_num : 0 ≤ (11137/58250:ℝ)) (mul_nonneg g11 g12))) (mul_nonneg (by norm_num : 0 ≤ (4353/116500:ℝ)) (mul_nonneg g11 g13))) (mul_nonneg (by norm_num : 0 ≤ (1249/29125:ℝ)) (mul_nonneg g14 g13))) (mul_nonneg (by norm_num : 0 ≤ (5528/320375:ℝ)) (mul_nonneg g15 g16))) (mul_nonneg (by norm_num : 0 ≤ (2683/640750:ℝ)) (mul_nonneg g15 g17))) (mul_nonneg (by norm_num : 0 ≤ (272601/2563000:ℝ)) (mul_nonneg g1 g2))) (mul_nonneg (by norm_num : 0 ≤ (17731/3844500:ℝ)) (mul_nonneg g1 g18))) (mul_nonneg (by norm_num : 0 ≤ (6851/116500:ℝ)) (mul_nonneg g19 g8))) (mul_nonneg (by norm_num : 0 ≤ (571/640750:ℝ)) (mul_nonneg g19 g20))) (mul_nonneg (by norm_num : 0 ≤ (115829/1281500:ℝ)) (mul_nonneg g12 g21))) (mul_nonneg (by norm_num : 0 ≤ (8979/640750:ℝ)) (mul_nonneg g12 g5))) (mul_nonneg (by norm_num : 0 ≤ (1533/205040:ℝ)) (mul_nonneg g12 g22))) (mul_nonneg (by norm_num : 0 ≤ (116287/1922250:ℝ)) (mul_nonneg g23 g24))) (mul_nonneg (by norm_num : 0 ≤ (5986/320375:ℝ)) (mul_nonneg g23 g25))) (mul_nonneg (by norm_num : 0 ≤ (27449/961125:ℝ)) (mul_nonneg g23 g26))) (mul_nonneg (by norm_num : 0 ≤ (20521/1281500:ℝ)) (mul_nonneg g23 g16))) (mul_nonneg (by norm_num : 0 ≤ (56293/961125:ℝ)) (mul_nonneg g13 g3))) (mul_nonneg (by norm_num : 0 ≤ (571/640750:ℝ)) (mul_nonneg g13 g27))) (mul_nonneg (by norm_num : 0 ≤ (6396/64075:ℝ)) (mul_nonneg g13 g5))) (mul_nonneg (by norm_num : 0 ≤ (56321/349500:ℝ)) (mul_nonneg g28 g16))) (mul_nonneg (by norm_num : 0 ≤ (80191/961125:ℝ)) (mul_nonneg g3 g20))) (mul_nonneg (by norm_num : 0 ≤ (342487/3844500:ℝ)) (mul_nonneg g4 g18))) (mul_nonneg (by norm_num : 0 ≤ (571/1281500:ℝ)) (mul_nonneg g26 g20))) (mul_nonneg (by norm_num : 0 ≤ (35059/1922250:ℝ)) (mul_nonneg g8 g29))) (mul_nonneg (by norm_num : 0 ≤ (6623/768900:ℝ)) (mul_nonneg g8 g18))) (mul_nonneg (by norm_num : 0 ≤ (2993/640750:ℝ)) (mul_nonneg g8 g30))) (mul_nonneg (by norm_num : 0 ≤ (1249/29125:ℝ)) (mul_nonneg g31 g17))) (mul_nonneg (by norm_num : 0 ≤ (5153/256300:ℝ)) (mul_nonneg g20 g17))
  have he : (4909/256300:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (21379/1281500:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9)) + (248997/2563000:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9)) + (8211/640750:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (219687/2563000:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (1/2:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * (x 0)) + (35059/1922250:ℝ) * ((x 0 + x 2 + x 5) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (37697/233000:ℝ) * ((x 4 + x 5 + (-1) * x 7) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (52423/1537800:ℝ) * ((x 5 + x 6 + x 9) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (11137/58250:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8)) + (4353/116500:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8)) + (1249/29125:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8)) + (5528/320375:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * (x 3)) + (2683/640750:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * (x 6)) + (272601/2563000:ℝ) * (((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) * ((2) * x 4 + (-2) * x 5 + x 7 + x 8 + (-1) * x 9)) + (17731/3844500:ℝ) * (((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) + (6851/116500:ℝ) * (((2) * x 1 + x 8) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (571/640750:ℝ) * (((2) * x 1 + x 8) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (115829/1281500:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) * ((-1) * x 2 + x 3 + (2) * x 5 + (-2) * x 6 + x 9)) + (8979/640750:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (1533/205040:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4 + (-1) * x 6 + x 8) * ((2) * x 5 + (-2) * x 6 + (2) * x 9)) + (116287/1922250:ℝ) * (((2) * x 2 + (-2) * x 3 + (-1) * x 7 + x 8 + x 9) * ((-2) * x 6 + x 8)) + (5986/320375:ℝ) * (((2) * x 2 + (-2) * x 3 + (-1) * x 7 + x 8 + x 9) * (x 1 + (-1) * x 2 + (-2) * x 4 + (2) * x 5 + (-1) * x 7)) + (27449/961125:ℝ) * (((2) * x 2 + (-2) * x 3 + (-1) * x 7 + x 8 + x 9) * ((-1) * x 6 + (2) * x 8)) + (20521/1281500:ℝ) * (((2) * x 2 + (-2) * x 3 + (-1) * x 7 + x 8 + x 9) * (x 3)) + (56293/961125:ℝ) * (((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) * ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9)) + (571/640750:ℝ) * (((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) * (x 0 + (-1) * x 2 + (2) * x 4 + (-1) * x 5 + (2) * x 7)) + (6396/64075:ℝ) * (((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (56321/349500:ℝ) * (((2) * x 5 + (-2) * x 6 + (-1) * x 7 + x 8 + x 9) * (x 3)) + (80191/961125:ℝ) * (((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (342487/3844500:ℝ) * (((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) + (571/1281500:ℝ) * (((-1) * x 6 + (2) * x 8) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (35059/1922250:ℝ) * ((x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) * ((-1) * x 6 + (2) * x 9)) + (6623/768900:ℝ) * ((x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) + (2993/640750:ℝ) * ((x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) * (x 4 + (-1) * x 6 + (2) * x 7 + (-1) * x 8 + (2) * x 9)) + (1249/29125:ℝ) * ((x 0 + (-2) * x 2 + x 3 + (2) * x 5 + (-1) * x 6) * (x 6)) + (5153/256300:ℝ) * (((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8) * (x 6)) + (-1:ℝ) * plucker0 x + (1:ℝ) * plucker1 x + (6851/58250:ℝ) * plucker3 x + (-17988/29125:ℝ) * plucker4 x = -(x 0 * x 0) := by
    unfold plucker0 plucker1 plucker3 plucker4
    ring
  rw [hP0, hP1, hP3, hP4] at he
  simp only [mul_zero,add_zero] at he
  rw [he] at hsum
  have hp : 0 < x 0 := by
    have hh := hpos 0 1 2 (by decide) (by decide)
    change 0 < (0:ℝ) + x 0 + 0 at hh
    linarith only [hh]
  nlinarith only [hsum,sq_pos_of_pos hp]

theorem close_0012 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (_hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 5)
    (_hG2 : Gate x 2 4 1)
    (hG3 : Gate x 3 0 2)
    : False := by
  have g0 : 0 ≤ ((-2) * x 3 + x 8) := by
    have hh := (hG1 1 (Or.inl rfl) 0).2
    change 0 ≤ ((x 1 + x 8 + (-x 3)) + (((0:ℝ) + (0:ℝ) + (-x 1)) + ((0:ℝ) + (0:ℝ) + (-x 3)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((-2) * x 6 + x 8) := by
    have hh := (hG1 2 (Or.inr rfl) 0).2
    change 0 ≤ ((x 4 + x 8 + (-x 6)) + (((0:ℝ) + (0:ℝ) + (-x 4)) + ((0:ℝ) + (0:ℝ) + (-x 6)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ (x 6 + (-2) * x 8) := by
    have hh := (hG3 3 (Or.inl rfl) 5).1
    change 0 ≤ (((0:ℝ) + (0:ℝ) + x 4) - ((x 8 + (0:ℝ) + (0:ℝ)) + (x 8 + (-x 6) + x 4))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (1/2:ℝ) * ((-2) * x 3 + x 8) + (1/6:ℝ) * ((-2) * x 6 + x 8) + (1/3:ℝ) * (x 6 + (-2) * x 8) := by
    exact add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g0)) (mul_nonneg (by norm_num : 0 ≤ (1/6:ℝ)) g1)) (mul_nonneg (by norm_num : 0 ≤ (1/3:ℝ)) g2)
  have he : (1/2:ℝ) * ((-2) * x 3 + x 8) + (1/6:ℝ) * ((-2) * x 6 + x 8) + (1/3:ℝ) * (x 6 + (-2) * x 8) = -(x 3) := by
    ring
  rw [he] at hsum
  have hp := hpos 0 1 5 (by decide) (by decide)
  change 0 < ((0:ℝ) + x 3 + (0:ℝ)) at hp
  linarith only [hsum,hp]

theorem close_002 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 5)
    (hG2 : Gate x 2 5 1)
    : False := by
  have g0 : 0 ≤ ((-1) * x 0 + (-1) * x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).1
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) - (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) := by
    have hh := (hG0 1 (Or.inr rfl) 3).1
    change 0 ≤ ((x 0 + x 5 + (-x 2)) - ((x 1 + (-x 4) + (-x 0)) + (x 1 + x 7 + (-x 2)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) := by
    have hh := (hG1 2 (Or.inr rfl) 1).2
    change 0 ≤ ((x 4 + x 8 + (-x 6)) + (((-x 0) + x 1 + (-x 4)) + ((-x 0) + x 3 + (-x 6)))) at hh
    linarith only [hh]
  have g3 : 0 ≤ (x 1 + (-1) * x 3 + (-2) * x 4 + (2) * x 6 + (-1) * x 8) := by
    have hh := (hG2 2 (Or.inl rfl) 3).1
    change 0 ≤ ((x 6 + (-x 3) + x 0) - ((x 4 + x 8 + (-x 6)) + (x 4 + (-x 1) + x 0))) at hh
    linarith only [hh]
  have g4 : 0 ≤ (x 2 + (-1) * x 3 + (-2) * x 5 + (2) * x 6 + (-1) * x 9) := by
    have hh := (hG2 2 (Or.inl rfl) 4).1
    change 0 ≤ ((x 6 + (-x 3) + x 0) - ((x 5 + x 9 + (-x 6)) + (x 5 + (-x 2) + x 0))) at hh
    linarith only [hh]
  have g5 : 0 ≤ (x 7 + (-1) * x 8 + x 9) := by
    have hh := (hpos 3 4 5 (by decide) (by decide)).le
    change 0 ≤ (x 7 + x 9 + (-x 8)) at hh
    linarith only [hh]
  have hsum : 0 ≤ (1/2:ℝ) * ((-1) * x 0 + (-1) * x 2 + x 5) + (1/2:ℝ) * ((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) + (3/4:ℝ) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) + (1/4:ℝ) * (x 1 + (-1) * x 3 + (-2) * x 4 + (2) * x 6 + (-1) * x 8) + (1/2:ℝ) * (x 2 + (-1) * x 3 + (-2) * x 5 + (2) * x 6 + (-1) * x 9) + (1/2:ℝ) * (x 7 + (-1) * x 8 + x 9) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g0)) (mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g1)) (mul_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) g2)) (mul_nonneg (by norm_num : 0 ≤ (1/4:ℝ)) g3)) (mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g4)) (mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g5)
  have he : (1/2:ℝ) * ((-1) * x 0 + (-1) * x 2 + x 5) + (1/2:ℝ) * ((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) + (3/4:ℝ) * ((-2) * x 0 + x 1 + x 3 + (-2) * x 6 + x 8) + (1/4:ℝ) * (x 1 + (-1) * x 3 + (-2) * x 4 + (2) * x 6 + (-1) * x 8) + (1/2:ℝ) * (x 2 + (-1) * x 3 + (-2) * x 5 + (2) * x 6 + (-1) * x 9) + (1/2:ℝ) * (x 7 + (-1) * x 8 + x 9) = -(x 0) := by
    ring
  rw [he] at hsum
  have hp := hpos 0 1 2 (by decide) (by decide)
  change 0 < ((0:ℝ) + x 0 + (0:ℝ)) at hp
  linarith only [hsum,hp]

theorem close_010 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 0)
    (hG2 : Gate x 2 4 0)
    : False := by
  have g0 : 0 ≤ ((-2) * x 2 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) := by
    have hh := (hG0 1 (Or.inr rfl) 3).1
    change 0 ≤ ((x 0 + x 5 + (-x 2)) - ((x 1 + (-x 4) + (-x 0)) + (x 1 + x 7 + (-x 2)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((-2) * x 0 + (2) * x 1 + (-1) * x 4) := by
    have hh := (hG1 1 (Or.inl rfl) 2).1
    change 0 ≤ ((x 1 + (0:ℝ) + (0:ℝ)) - ((x 0 + x 4 + (-x 1)) + (x 0 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g3 : 0 ≤ ((2) * x 4 + (-2) * x 5 + x 7) := by
    have hh := (hG1 2 (Or.inr rfl) 4).1
    change 0 ≤ ((x 4 + (0:ℝ) + (0:ℝ)) - ((x 5 + (-x 7) + (-x 4)) + (x 5 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g4 : 0 ≤ ((-2) * x 1 + x 2) := by
    have hh := (hG2 3 (Or.inr rfl) 1).2
    change 0 ≤ ((x 7 + (0:ℝ) + (0:ℝ)) + (((-x 1) + x 2 + (-x 7)) + ((-x 1) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (1/4:ℝ) * ((-2) * x 2 + x 5) + (1/4:ℝ) * ((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) + (3/4:ℝ) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4) + (1/4:ℝ) * ((2) * x 4 + (-2) * x 5 + x 7) + (1/2:ℝ) * ((-2) * x 1 + x 2) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (1/4:ℝ)) g0)) (mul_nonneg (by norm_num : 0 ≤ (1/4:ℝ)) g1)) (mul_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) g2)) (mul_nonneg (by norm_num : 0 ≤ (1/4:ℝ)) g3)) (mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g4)
  have he : (1/4:ℝ) * ((-2) * x 2 + x 5) + (1/4:ℝ) * ((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) + (3/4:ℝ) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4) + (1/4:ℝ) * ((2) * x 4 + (-2) * x 5 + x 7) + (1/2:ℝ) * ((-2) * x 1 + x 2) = -(x 0) := by
    ring
  rw [he] at hsum
  have hp := hpos 0 1 2 (by decide) (by decide)
  change 0 < ((0:ℝ) + x 0 + (0:ℝ)) at hp
  linarith only [hsum,hp]

theorem close_0110 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hG0 : Gate x 0 2 4)
    (_hG1 : Gate x 1 3 0)
    (hG2 : Gate x 2 4 1)
    (hG3 : Gate x 3 5 1)
    : False := by
  have g0 : 0 ≤ ((-1) * x 0 + (-1) * x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).1
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) - (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 1 (Or.inr rfl) 5).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + ((x 3 + (-x 6) + (-x 0)) + (x 3 + (-x 9) + (-x 2)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((-1) * x 2 + x 3 + (2) * x 5 + (-2) * x 6 + x 9) := by
    have hh := (hG2 2 (Or.inl rfl) 5).1
    change 0 ≤ ((x 5 + (-x 2) + x 0) - ((x 6 + (-x 9) + (-x 5)) + (x 6 + (-x 3) + x 0))) at hh
    linarith only [hh]
  have g3 : 0 ≤ ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-2) * x 5 + x 6) := by
    have hh := (hG3 4 (Or.inr rfl) 2).2
    change 0 ≤ ((x 9 + (-x 3) + x 2) + (((-x 5) + x 6 + (-x 9)) + ((-x 5) + (-x 0) + x 2))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (1/2:ℝ) * ((-1) * x 0 + (-1) * x 2 + x 5) + (1/6:ℝ) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) + (1/6:ℝ) * ((-1) * x 2 + x 3 + (2) * x 5 + (-2) * x 6 + x 9) + (1/2:ℝ) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-2) * x 5 + x 6) := by
    exact add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g0)) (mul_nonneg (by norm_num : 0 ≤ (1/6:ℝ)) g1)) (mul_nonneg (by norm_num : 0 ≤ (1/6:ℝ)) g2)) (mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g3)
  have he : (1/2:ℝ) * ((-1) * x 0 + (-1) * x 2 + x 5) + (1/6:ℝ) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) + (1/6:ℝ) * ((-1) * x 2 + x 3 + (2) * x 5 + (-2) * x 6 + x 9) + (1/2:ℝ) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-2) * x 5 + x 6) = -(x 0) := by
    ring
  rw [he] at hsum
  have hp := hpos 0 1 2 (by decide) (by decide)
  change 0 < ((0:ℝ) + x 0 + (0:ℝ)) at hp
  linarith only [hsum,hp]

theorem close_0111 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hP0 : plucker0 x=0) (hP1 : plucker1 x=0) (_hP2 : plucker2 x=0)
    (_hP3 : plucker3 x=0) (_hP4 : plucker4 x=0)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 0)
    (hG2 : Gate x 2 4 1)
    (hG3 : Gate x 3 5 2)
    : False := by
  have g0 : 0 ≤ ((-1) * x 0 + (-1) * x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).1
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) - (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((2) * x 3 + (-1) * x 8) := by
    have hh := (hG1 1 (Or.inl rfl) 5).2
    change 0 ≤ ((x 1 + (0:ℝ) + (0:ℝ)) + ((x 3 + (-x 8) + (-x 1)) + (x 3 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((2) * x 0 + (-1) * x 2) := by
    have hh := (hG2 2 (Or.inl rfl) 0).2
    change 0 ≤ ((x 5 + (-x 2) + x 0) + (((0:ℝ) + (0:ℝ) + (-x 5)) + ((0:ℝ) + (0:ℝ) + x 0))) at hh
    linarith only [hh]
  have g3 : 0 ≤ ((-1) * x 6 + (2) * x 8) := by
    have hh := (hG3 3 (Or.inl rfl) 0).1
    change 0 ≤ ((x 8 + (-x 6) + x 4) - (((0:ℝ) + (0:ℝ) + (-x 8)) + ((0:ℝ) + (0:ℝ) + x 4))) at hh
    linarith only [hh]
  have g4 : 0 ≤ (x 0 + x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g5 : 0 ≤ ((-1) * x 6 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 0).1
    change 0 ≤ ((x 9 + (-x 6) + x 5) - (((0:ℝ) + (0:ℝ) + (-x 9)) + ((0:ℝ) + (0:ℝ) + x 5))) at hh
    linarith only [hh]
  have g6 : 0 ≤ ((2) * x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 2).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + (0:ℝ) + (0:ℝ)) + ((0:ℝ) + x 5 + (0:ℝ)))) at hh
    linarith only [hh]
  have g7 : 0 ≤ ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 1 (Or.inr rfl) 5).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + ((x 3 + (-x 6) + (-x 0)) + (x 3 + (-x 9) + (-x 2)))) at hh
    linarith only [hh]
  have g8 : 0 ≤ ((-2) * x 0 + (2) * x 1 + (-1) * x 4) := by
    have hh := (hG1 1 (Or.inl rfl) 2).1
    change 0 ≤ ((x 1 + (0:ℝ) + (0:ℝ)) - ((x 0 + x 4 + (-x 1)) + (x 0 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g9 : 0 ≤ ((-1) * x 4 + x 5 + x 7) := by
    have hh := (hG0 0 (Or.inl rfl) 3).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + (-x 4) + (0:ℝ)) + ((0:ℝ) + x 7 + (0:ℝ)))) at hh
    linarith only [hh]
  have g10 : 0 ≤ ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5) := by
    have hh := (hG2 3 (Or.inr rfl) 2).2
    change 0 ≤ ((x 7 + (-x 2) + x 1) + (((-x 4) + x 5 + (-x 7)) + ((-x 4) + (-x 0) + x 1))) at hh
    linarith only [hh]
  have g11 : 0 ≤ (x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 0 (Or.inl rfl) 5).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + (-x 6) + (0:ℝ)) + ((0:ℝ) + (-x 9) + (0:ℝ)))) at hh
    linarith only [hh]
  have g12 : 0 ≤ ((2) * x 0 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).1
    change 0 ≤ ((x 0 + x 5 + (-x 2)) - (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g13 : 0 ≤ ((-2) * x 0 + x 1) := by
    have hh := (hG1 2 (Or.inr rfl) 1).2
    change 0 ≤ ((x 4 + (0:ℝ) + (0:ℝ)) + (((-x 0) + x 1 + (-x 4)) + ((-x 0) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g14 : 0 ≤ ((-2) * x 2 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g15 : 0 ≤ ((2) * x 0 + x 4) := by
    have hh := (hG1 1 (Or.inl rfl) 2).2
    change 0 ≤ ((x 1 + (0:ℝ) + (0:ℝ)) + ((x 0 + x 4 + (-x 1)) + (x 0 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g16 : 0 ≤ ((2) * x 0 + (-1) * x 1 + (2) * x 4) := by
    have hh := (hG1 2 (Or.inr rfl) 1).1
    change 0 ≤ ((x 4 + (0:ℝ) + (0:ℝ)) - (((-x 0) + x 1 + (-x 4)) + ((-x 0) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g17 : 0 ≤ ((2) * x 4 + (-2) * x 5 + x 7) := by
    have hh := (hG1 2 (Or.inr rfl) 4).1
    change 0 ≤ ((x 4 + (0:ℝ) + (0:ℝ)) - ((x 5 + (-x 7) + (-x 4)) + (x 5 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g18 : 0 ≤ ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9) := by
    have hh := (hG2 2 (Or.inl rfl) 5).2
    change 0 ≤ ((x 5 + (-x 2) + x 0) + ((x 6 + (-x 9) + (-x 5)) + (x 6 + (-x 3) + x 0))) at hh
    linarith only [hh]
  have g19 : 0 ≤ (x 0 + (-1) * x 2 + (2) * x 4 + (-1) * x 5 + (2) * x 7) := by
    have hh := (hG2 3 (Or.inr rfl) 2).1
    change 0 ≤ ((x 7 + (-x 2) + x 1) - (((-x 4) + x 5 + (-x 7)) + ((-x 4) + (-x 0) + x 1))) at hh
    linarith only [hh]
  have g20 : 0 ≤ ((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) := by
    have hh := (hG0 1 (Or.inr rfl) 3).1
    change 0 ≤ ((x 0 + x 5 + (-x 2)) - ((x 1 + (-x 4) + (-x 0)) + (x 1 + x 7 + (-x 2)))) at hh
    linarith only [hh]
  have g21 : 0 ≤ (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9) := by
    have hh := (hG3 3 (Or.inl rfl) 4).1
    change 0 ≤ ((x 8 + (-x 6) + x 4) - ((x 7 + x 9 + (-x 8)) + (x 7 + (-x 5) + x 4))) at hh
    linarith only [hh]
  have g22 : 0 ≤ ((2) * x 4) := by
    have hh := (hG1 2 (Or.inr rfl) 0).1
    change 0 ≤ ((x 4 + (0:ℝ) + (0:ℝ)) - (((0:ℝ) + (0:ℝ) + (-x 4)) + ((0:ℝ) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g23 : 0 ≤ ((2) * x 1) := by
    have hh := (hG1 1 (Or.inl rfl) 0).1
    change 0 ≤ ((x 1 + (0:ℝ) + (0:ℝ)) - (((0:ℝ) + (0:ℝ) + (-x 1)) + ((0:ℝ) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g24 : 0 ≤ ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8) := by
    have hh := (hG3 4 (Or.inr rfl) 3).2
    change 0 ≤ ((x 9 + (-x 6) + x 5) + (((-x 7) + x 8 + (-x 9)) + ((-x 7) + (-x 4) + x 5))) at hh
    linarith only [hh]
  have g25 : 0 ≤ ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9) := by
    have hh := (hG2 3 (Or.inr rfl) 5).1
    change 0 ≤ ((x 7 + (-x 2) + x 1) - ((x 8 + (-x 9) + (-x 7)) + (x 8 + (-x 3) + x 1))) at hh
    linarith only [hh]
  have g26 : 0 ≤ ((2) * x 5 + (-1) * x 6) := by
    have hh := (hG3 4 (Or.inr rfl) 0).2
    change 0 ≤ ((x 9 + (-x 6) + x 5) + (((0:ℝ) + (0:ℝ) + (-x 9)) + ((0:ℝ) + (0:ℝ) + x 5))) at hh
    linarith only [hh]
  have g27 : 0 ≤ ((2) * x 2 + (-1) * x 7) := by
    have hh := (hG1 1 (Or.inl rfl) 4).2
    change 0 ≤ ((x 1 + (0:ℝ) + (0:ℝ)) + ((x 2 + (-x 7) + (-x 1)) + (x 2 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g28 : 0 ≤ (x 1 + (-1) * x 2 + (-2) * x 4 + (2) * x 5 + (-1) * x 7) := by
    have hh := (hG2 2 (Or.inl rfl) 3).1
    change 0 ≤ ((x 5 + (-x 2) + x 0) - ((x 4 + x 7 + (-x 5)) + (x 4 + (-x 1) + x 0))) at hh
    linarith only [hh]
  have g29 : 0 ≤ ((2) * x 1 + (-2) * x 2 + (2) * x 7) := by
    have hh := (hG2 3 (Or.inr rfl) 1).1
    change 0 ≤ ((x 7 + (-x 2) + x 1) - (((-x 1) + x 2 + (-x 7)) + ((-x 1) + (0:ℝ) + x 1))) at hh
    linarith only [hh]
  have g30 : 0 ≤ ((2) * x 6 + (-1) * x 8) := by
    have hh := (hG1 2 (Or.inr rfl) 5).2
    change 0 ≤ ((x 4 + (0:ℝ) + (0:ℝ)) + ((x 6 + (-x 8) + (-x 4)) + (x 6 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g31 : 0 ≤ (x 0 + (-2) * x 1 + x 3 + (2) * x 4 + (-1) * x 6) := by
    have hh := (hG3 3 (Or.inl rfl) 1).2
    change 0 ≤ ((x 8 + (-x 6) + x 4) + (((-x 1) + x 3 + (-x 8)) + ((-x 1) + x 0 + x 4))) at hh
    linarith only [hh]
  have g32 : 0 ≤ ((2) * x 0 + (-1) * x 1 + (-1) * x 2 + (2) * x 4 + x 7) := by
    have hh := (hG2 2 (Or.inl rfl) 3).2
    change 0 ≤ ((x 5 + (-x 2) + x 0) + ((x 4 + x 7 + (-x 5)) + (x 4 + (-x 1) + x 0))) at hh
    linarith only [hh]
  have g33 : 0 ≤ ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9) := by
    have hh := (hG3 4 (Or.inr rfl) 1).1
    change 0 ≤ ((x 9 + (-x 6) + x 5) - (((-x 2) + x 3 + (-x 9)) + ((-x 2) + x 0 + x 5))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (352360/187923527:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 3 + (-1) * x 8)) + (55972489/563770581:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 0 + (-1) * x 2)) + (492313/187923527:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((-1) * x 6 + (2) * x 8)) + (375754/563770581:ℝ) * ((x 0 + x 2 + x 5) * ((-1) * x 6 + (2) * x 9)) + (4882105/751694108:ℝ) * (((2) * x 5) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (164565875/4510164648:ℝ) * (((2) * x 5) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (100157659/1503388216:ℝ) * (((-1) * x 4 + x 5 + x 7) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (24776203/2255082324:ℝ) * (((-1) * x 4 + x 5 + x 7) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (269965679/4510164648:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (10683637/751694108:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (24623183/4510164648:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + x 1)) + (120105637/1127541162:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 0 + x 4)) + (751508/563770581:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 3 + (-1) * x 8)) + (467590753/4510164648:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 0 + (-1) * x 1 + (2) * x 4)) + (1503016/563770581:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 4 + (-2) * x 5 + x 7)) + (10888775/1127541162:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9)) + (11084709/751694108:ℝ) * (((-2) * x 2 + x 5) * (x 0 + (-1) * x 2 + (2) * x 4 + (-1) * x 5 + (2) * x 7)) + (464655775/4510164648:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (10546543/751694108:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * ((2) * x 4 + (-2) * x 5 + x 7)) + (34757143/1127541162:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * ((2) * x 0 + (-1) * x 2)) + (22437769/2255082324:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (1121389/3006776432:ℝ) * (((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) * ((2) * x 4)) + (150909217/1503388216:ℝ) * (((2) * x 1) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (2264065/751694108:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (8964247/375847054:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4) * ((2) * x 5 + (-1) * x 6)) + (10246755/751694108:ℝ) * (((2) * x 0 + x 4) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (10546543/751694108:ℝ) * (((2) * x 2 + (-1) * x 7) * (x 1 + (-1) * x 2 + (-2) * x 4 + (2) * x 5 + (-1) * x 7)) + (7005051/187923527:ℝ) * (((2) * x 2 + (-1) * x 7) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (100157659/1503388216:ℝ) * (((2) * x 3 + (-1) * x 8) * ((2) * x 4)) + (942013/375847054:ℝ) * (((2) * x 0 + (-1) * x 1 + (2) * x 4) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (5819546/563770581:ℝ) * (((2) * x 0 + (-1) * x 1 + (2) * x 4) * ((-1) * x 6 + (2) * x 9)) + (27108831/187923527:ℝ) * (((-2) * x 0 + x 1) * ((2) * x 0 + (-1) * x 2)) + (925943/1503388216:ℝ) * (((-2) * x 0 + x 1) * ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9)) + (464655775/2255082324:ℝ) * (((-2) * x 0 + x 1) * ((2) * x 1 + (-2) * x 2 + (2) * x 7)) + (60238235/1503388216:ℝ) * (((-2) * x 0 + x 1) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (8242783/375847054:ℝ) * (((2) * x 6 + (-1) * x 8) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (12391791/375847054:ℝ) * (((2) * x 0 + (-1) * x 2) * (x 0 + (-2) * x 1 + x 3 + (2) * x 4 + (-1) * x 6)) + (375754/563770581:ℝ) * (((2) * x 0 + (-1) * x 2) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (22437769/2255082324:ℝ) * (((2) * x 0 + (-1) * x 1 + (-1) * x 2 + (2) * x 4 + x 7) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (8546069/375847054:ℝ) * (((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (352360/187923527:ℝ)) (mul_nonneg g0 g1))) (mul_nonneg (by norm_num : 0 ≤ (55972489/563770581:ℝ)) (mul_nonneg g0 g2))) (mul_nonneg (by norm_num : 0 ≤ (492313/187923527:ℝ)) (mul_nonneg g0 g3))) (mul_nonneg (by norm_num : 0 ≤ (375754/563770581:ℝ)) (mul_nonneg g4 g5))) (mul_nonneg (by norm_num : 0 ≤ (4882105/751694108:ℝ)) (mul_nonneg g6 g7))) (mul_nonneg (by norm_num : 0 ≤ (164565875/4510164648:ℝ)) (mul_nonneg g6 g8))) (mul_nonneg (by norm_num : 0 ≤ (100157659/1503388216:ℝ)) (mul_nonneg g9 g8))) (mul_nonneg (by norm_num : 0 ≤ (24776203/2255082324:ℝ)) (mul_nonneg g9 g10))) (mul_nonneg (by norm_num : 0 ≤ (269965679/4510164648:ℝ)) (mul_nonneg g11 g8))) (mul_nonneg (by norm_num : 0 ≤ (10683637/751694108:ℝ)) (mul_nonneg g11 g10))) (mul_nonneg (by norm_num : 0 ≤ (24623183/4510164648:ℝ)) (mul_nonneg g12 g13))) (mul_nonneg (by norm_num : 0 ≤ (120105637/1127541162:ℝ)) (mul_nonneg g14 g15))) (mul_nonneg (by norm_num : 0 ≤ (751508/563770581:ℝ)) (mul_nonneg g14 g1))) (mul_nonneg (by norm_num : 0 ≤ (467590753/4510164648:ℝ)) (mul_nonneg g14 g16))) (mul_nonneg (by norm_num : 0 ≤ (1503016/563770581:ℝ)) (mul_nonneg g14 g17))) (mul_nonneg (by norm_num : 0 ≤ (10888775/1127541162:ℝ)) (mul_nonneg g14 g18))) (mul_nonneg (by norm_num : 0 ≤ (11084709/751694108:ℝ)) (mul_nonneg g14 g19))) (mul_nonneg (by norm_num : 0 ≤ (464655775/4510164648:ℝ)) (mul_nonneg g20 g8))) (mul_nonneg (by norm_num : 0 ≤ (10546543/751694108:ℝ)) (mul_nonneg g20 g17))) (mul_nonneg (by norm_num : 0 ≤ (34757143/1127541162:ℝ)) (mul_nonneg g20 g2))) (mul_nonneg (by norm_num : 0 ≤ (22437769/2255082324:ℝ)) (mul_nonneg g20 g21))) (mul_nonneg (by norm_num : 0 ≤ (1121389/3006776432:ℝ)) (mul_nonneg g7 g22))) (mul_nonneg (by norm_num : 0 ≤ (150909217/1503388216:ℝ)) (mul_nonneg g23 g24))) (mul_nonneg (by norm_num : 0 ≤ (2264065/751694108:ℝ)) (mul_nonneg g8 g25))) (mul_nonneg (by norm_num : 0 ≤ (8964247/375847054:ℝ)) (mul_nonneg g8 g26))) (mul_nonneg (by norm_num : 0 ≤ (10246755/751694108:ℝ)) (mul_nonneg g15 g24))) (mul_nonneg (by norm_num : 0 ≤ (10546543/751694108:ℝ)) (mul_nonneg g27 g28))) (mul_nonneg (by norm_num : 0 ≤ (7005051/187923527:ℝ)) (mul_nonneg g27 g10))) (mul_nonneg (by norm_num : 0 ≤ (100157659/1503388216:ℝ)) (mul_nonneg g1 g22))) (mul_nonneg (by norm_num : 0 ≤ (942013/375847054:ℝ)) (mul_nonneg g16 g21))) (mul_nonneg (by norm_num : 0 ≤ (5819546/563770581:ℝ)) (mul_nonneg g16 g5))) (mul_nonneg (by norm_num : 0 ≤ (27108831/187923527:ℝ)) (mul_nonneg g13 g2))) (mul_nonneg (by norm_num : 0 ≤ (925943/1503388216:ℝ)) (mul_nonneg g13 g18))) (mul_nonneg (by norm_num : 0 ≤ (464655775/2255082324:ℝ)) (mul_nonneg g13 g29))) (mul_nonneg (by norm_num : 0 ≤ (60238235/1503388216:ℝ)) (mul_nonneg g13 g25))) (mul_nonneg (by norm_num : 0 ≤ (8242783/375847054:ℝ)) (mul_nonneg g30 g10))) (mul_nonneg (by norm_num : 0 ≤ (12391791/375847054:ℝ)) (mul_nonneg g2 g31))) (mul_nonneg (by norm_num : 0 ≤ (375754/563770581:ℝ)) (mul_nonneg g2 g21))) (mul_nonneg (by norm_num : 0 ≤ (22437769/2255082324:ℝ)) (mul_nonneg g32 g21))) (mul_nonneg (by norm_num : 0 ≤ (8546069/375847054:ℝ)) (mul_nonneg g10 g33))
  have he : (352360/187923527:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 3 + (-1) * x 8)) + (55972489/563770581:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 0 + (-1) * x 2)) + (492313/187923527:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((-1) * x 6 + (2) * x 8)) + (375754/563770581:ℝ) * ((x 0 + x 2 + x 5) * ((-1) * x 6 + (2) * x 9)) + (4882105/751694108:ℝ) * (((2) * x 5) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9)) + (164565875/4510164648:ℝ) * (((2) * x 5) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (100157659/1503388216:ℝ) * (((-1) * x 4 + x 5 + x 7) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (24776203/2255082324:ℝ) * (((-1) * x 4 + x 5 + x 7) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (269965679/4510164648:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (10683637/751694108:ℝ) * ((x 5 + (-1) * x 6 + (-1) * x 9) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (24623183/4510164648:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + x 1)) + (120105637/1127541162:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 0 + x 4)) + (751508/563770581:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 3 + (-1) * x 8)) + (467590753/4510164648:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 0 + (-1) * x 1 + (2) * x 4)) + (1503016/563770581:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 4 + (-2) * x 5 + x 7)) + (10888775/1127541162:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9)) + (11084709/751694108:ℝ) * (((-2) * x 2 + x 5) * (x 0 + (-1) * x 2 + (2) * x 4 + (-1) * x 5 + (2) * x 7)) + (464655775/4510164648:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (10546543/751694108:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * ((2) * x 4 + (-2) * x 5 + x 7)) + (34757143/1127541162:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * ((2) * x 0 + (-1) * x 2)) + (22437769/2255082324:ℝ) * (((2) * x 0 + (-2) * x 1 + x 4 + x 5 + (-1) * x 7) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (1121389/3006776432:ℝ) * (((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) * ((2) * x 4)) + (150909217/1503388216:ℝ) * (((2) * x 1) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (2264065/751694108:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (8964247/375847054:ℝ) * (((-2) * x 0 + (2) * x 1 + (-1) * x 4) * ((2) * x 5 + (-1) * x 6)) + (10246755/751694108:ℝ) * (((2) * x 0 + x 4) * ((-1) * x 4 + (2) * x 5 + (-1) * x 6 + (-2) * x 7 + x 8)) + (10546543/751694108:ℝ) * (((2) * x 2 + (-1) * x 7) * (x 1 + (-1) * x 2 + (-2) * x 4 + (2) * x 5 + (-1) * x 7)) + (7005051/187923527:ℝ) * (((2) * x 2 + (-1) * x 7) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (100157659/1503388216:ℝ) * (((2) * x 3 + (-1) * x 8) * ((2) * x 4)) + (942013/375847054:ℝ) * (((2) * x 0 + (-1) * x 1 + (2) * x 4) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (5819546/563770581:ℝ) * (((2) * x 0 + (-1) * x 1 + (2) * x 4) * ((-1) * x 6 + (2) * x 9)) + (27108831/187923527:ℝ) * (((-2) * x 0 + x 1) * ((2) * x 0 + (-1) * x 2)) + (925943/1503388216:ℝ) * (((-2) * x 0 + x 1) * ((2) * x 0 + (-1) * x 2 + (-1) * x 3 + (2) * x 6 + (-1) * x 9)) + (464655775/2255082324:ℝ) * (((-2) * x 0 + x 1) * ((2) * x 1 + (-2) * x 2 + (2) * x 7)) + (60238235/1503388216:ℝ) * (((-2) * x 0 + x 1) * ((-1) * x 2 + x 3 + (2) * x 7 + (-2) * x 8 + x 9)) + (8242783/375847054:ℝ) * (((2) * x 6 + (-1) * x 8) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (12391791/375847054:ℝ) * (((2) * x 0 + (-1) * x 2) * (x 0 + (-2) * x 1 + x 3 + (2) * x 4 + (-1) * x 6)) + (375754/563770581:ℝ) * (((2) * x 0 + (-1) * x 2) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (22437769/2255082324:ℝ) * (((2) * x 0 + (-1) * x 1 + (-1) * x 2 + (2) * x 4 + x 7) * (x 5 + (-1) * x 6 + (-2) * x 7 + (2) * x 8 + (-1) * x 9)) + (8546069/375847054:ℝ) * (((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5) * ((-1) * x 0 + (2) * x 2 + (-1) * x 3 + (-1) * x 6 + (2) * x 9)) + (-2430586985/2255082324:ℝ) * plucker0 x + (116678459/375847054:ℝ) * plucker1 x = -(x 0 * x 0) := by
    unfold plucker0 plucker1
    ring
  rw [hP0, hP1] at he
  simp only [mul_zero,add_zero] at he
  rw [he] at hsum
  have hp : 0 < x 0 := by
    have hh := hpos 0 1 2 (by decide) (by decide)
    change 0 < (0:ℝ) + x 0 + 0 at hh
    linarith only [hh]
  nlinarith only [hsum,sq_pos_of_pos hp]

theorem close_0112 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hP0 : plucker0 x=0) (_hP1 : plucker1 x=0) (_hP2 : plucker2 x=0)
    (_hP3 : plucker3 x=0) (_hP4 : plucker4 x=0)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 3 0)
    (hG2 : Gate x 2 4 1)
    (hG3 : Gate x 3 0 2)
    : False := by
  have g0 : 0 ≤ ((-1) * x 0 + (-1) * x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).1
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) - (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((2) * x 1) := by
    have hh := (hG1 1 (Or.inl rfl) 0).1
    change 0 ≤ ((x 1 + (0:ℝ) + (0:ℝ)) - (((0:ℝ) + (0:ℝ) + (-x 1)) + ((0:ℝ) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ ((2) * x 1 + (-1) * x 2) := by
    have hh := (hG2 3 (Or.inr rfl) 0).2
    change 0 ≤ ((x 7 + (-x 2) + x 1) + (((0:ℝ) + (0:ℝ) + (-x 7)) + ((0:ℝ) + (0:ℝ) + x 1))) at hh
    linarith only [hh]
  have g3 : 0 ≤ (x 0 + x 2 + x 5) := by
    have hh := (hG0 0 (Or.inl rfl) 1).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + x 0 + (0:ℝ)) + ((0:ℝ) + x 2 + (0:ℝ)))) at hh
    linarith only [hh]
  have g4 : 0 ≤ ((-2) * x 0 + (2) * x 1 + (-1) * x 4) := by
    have hh := (hG1 1 (Or.inl rfl) 2).1
    change 0 ≤ ((x 1 + (0:ℝ) + (0:ℝ)) - ((x 0 + x 4 + (-x 1)) + (x 0 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g5 : 0 ≤ ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5) := by
    have hh := (hG2 3 (Or.inr rfl) 2).2
    change 0 ≤ ((x 7 + (-x 2) + x 1) + (((-x 4) + x 5 + (-x 7)) + ((-x 4) + (-x 0) + x 1))) at hh
    linarith only [hh]
  have g6 : 0 ≤ ((2) * x 0 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).1
    change 0 ≤ ((x 0 + x 5 + (-x 2)) - (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g7 : 0 ≤ ((-2) * x 0 + x 1) := by
    have hh := (hG1 2 (Or.inr rfl) 1).2
    change 0 ≤ ((x 4 + (0:ℝ) + (0:ℝ)) + (((-x 0) + x 1 + (-x 4)) + ((-x 0) + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g8 : 0 ≤ (x 5 + (-2) * x 7) := by
    have hh := (hG3 3 (Or.inl rfl) 4).1
    change 0 ≤ (((0:ℝ) + (0:ℝ) + x 4) - ((x 7 + (0:ℝ) + (0:ℝ)) + (x 7 + (-x 5) + x 4))) at hh
    linarith only [hh]
  have g9 : 0 ≤ ((-2) * x 2 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g10 : 0 ≤ ((2) * x 0 + x 4) := by
    have hh := (hG1 1 (Or.inl rfl) 2).2
    change 0 ≤ ((x 1 + (0:ℝ) + (0:ℝ)) + ((x 0 + x 4 + (-x 1)) + (x 0 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g11 : 0 ≤ ((2) * x 4 + (-2) * x 5 + x 7) := by
    have hh := (hG1 2 (Or.inr rfl) 4).1
    change 0 ≤ ((x 4 + (0:ℝ) + (0:ℝ)) - ((x 5 + (-x 7) + (-x 4)) + (x 5 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have g12 : 0 ≤ ((2) * x 4 + (-1) * x 5 + (2) * x 7) := by
    have hh := (hG3 3 (Or.inl rfl) 4).2
    change 0 ≤ (((0:ℝ) + (0:ℝ) + x 4) + ((x 7 + (0:ℝ) + (0:ℝ)) + (x 7 + (-x 5) + x 4))) at hh
    linarith only [hh]
  have g13 : 0 ≤ ((2) * x 0 + (-2) * x 2 + (2) * x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 2).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + ((x 0 + (0:ℝ) + (-x 0)) + (x 0 + x 5 + (-x 2)))) at hh
    linarith only [hh]
  have g14 : 0 ≤ ((2) * x 0 + (-1) * x 2) := by
    have hh := (hG2 2 (Or.inl rfl) 0).2
    change 0 ≤ ((x 5 + (-x 2) + x 0) + (((0:ℝ) + (0:ℝ) + (-x 5)) + ((0:ℝ) + (0:ℝ) + x 0))) at hh
    linarith only [hh]
  have g15 : 0 ≤ ((-1) * x 4 + (2) * x 5 + (-2) * x 7) := by
    have hh := (hG3 4 (Or.inr rfl) 3).2
    change 0 ≤ (((0:ℝ) + (0:ℝ) + x 5) + (((-x 7) + (0:ℝ) + (0:ℝ)) + ((-x 7) + (-x 4) + x 5))) at hh
    linarith only [hh]
  have g16 : 0 ≤ ((-1) * x 0 + (2) * x 2) := by
    have hh := (hG3 4 (Or.inr rfl) 1).1
    change 0 ≤ (((0:ℝ) + (0:ℝ) + x 5) - (((-x 2) + (0:ℝ) + (0:ℝ)) + ((-x 2) + x 0 + x 5))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (47/1498:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 1)) + (51/214:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 1 + (-1) * x 2)) + (449/2996:ℝ) * ((x 0 + x 2 + x 5) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (11/1498:ℝ) * ((x 0 + x 2 + x 5) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (32/749:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + x 1)) + (1/12:ℝ) * (((2) * x 0 + x 5) * (x 5 + (-2) * x 7)) + (67/1498:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 0 + x 4)) + (11/2247:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 4 + (-2) * x 5 + x 7)) + (727/8988:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 4 + (-1) * x 5 + (2) * x 7)) + (155/5992:ℝ) * (((2) * x 0 + (-2) * x 2 + (2) * x 5) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (100/749:ℝ) * (((-2) * x 0 + x 1) * ((2) * x 0 + (-1) * x 2)) + (358/2247:ℝ) * (((2) * x 0 + (-1) * x 2) * (x 5 + (-2) * x 7)) + (11/1498:ℝ) * (((2) * x 0 + (-1) * x 2) * ((-1) * x 4 + (2) * x 5 + (-2) * x 7)) + (173/1498:ℝ) * (((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5) * ((-1) * x 0 + (2) * x 2)) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (47/1498:ℝ)) (mul_nonneg g0 g1))) (mul_nonneg (by norm_num : 0 ≤ (51/214:ℝ)) (mul_nonneg g0 g2))) (mul_nonneg (by norm_num : 0 ≤ (449/2996:ℝ)) (mul_nonneg g3 g4))) (mul_nonneg (by norm_num : 0 ≤ (11/1498:ℝ)) (mul_nonneg g3 g5))) (mul_nonneg (by norm_num : 0 ≤ (32/749:ℝ)) (mul_nonneg g6 g7))) (mul_nonneg (by norm_num : 0 ≤ (1/12:ℝ)) (mul_nonneg g6 g8))) (mul_nonneg (by norm_num : 0 ≤ (67/1498:ℝ)) (mul_nonneg g9 g10))) (mul_nonneg (by norm_num : 0 ≤ (11/2247:ℝ)) (mul_nonneg g9 g11))) (mul_nonneg (by norm_num : 0 ≤ (727/8988:ℝ)) (mul_nonneg g9 g12))) (mul_nonneg (by norm_num : 0 ≤ (155/5992:ℝ)) (mul_nonneg g13 g4))) (mul_nonneg (by norm_num : 0 ≤ (100/749:ℝ)) (mul_nonneg g7 g14))) (mul_nonneg (by norm_num : 0 ≤ (358/2247:ℝ)) (mul_nonneg g14 g8))) (mul_nonneg (by norm_num : 0 ≤ (11/1498:ℝ)) (mul_nonneg g14 g15))) (mul_nonneg (by norm_num : 0 ≤ (173/1498:ℝ)) (mul_nonneg g5 g16))
  have he : (47/1498:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 1)) + (51/214:ℝ) * (((-1) * x 0 + (-1) * x 2 + x 5) * ((2) * x 1 + (-1) * x 2)) + (449/2996:ℝ) * ((x 0 + x 2 + x 5) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (11/1498:ℝ) * ((x 0 + x 2 + x 5) * ((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5)) + (32/749:ℝ) * (((2) * x 0 + x 5) * ((-2) * x 0 + x 1)) + (1/12:ℝ) * (((2) * x 0 + x 5) * (x 5 + (-2) * x 7)) + (67/1498:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 0 + x 4)) + (11/2247:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 4 + (-2) * x 5 + x 7)) + (727/8988:ℝ) * (((-2) * x 2 + x 5) * ((2) * x 4 + (-1) * x 5 + (2) * x 7)) + (155/5992:ℝ) * (((2) * x 0 + (-2) * x 2 + (2) * x 5) * ((-2) * x 0 + (2) * x 1 + (-1) * x 4)) + (100/749:ℝ) * (((-2) * x 0 + x 1) * ((2) * x 0 + (-1) * x 2)) + (358/2247:ℝ) * (((2) * x 0 + (-1) * x 2) * (x 5 + (-2) * x 7)) + (11/1498:ℝ) * (((2) * x 0 + (-1) * x 2) * ((-1) * x 4 + (2) * x 5 + (-2) * x 7)) + (173/1498:ℝ) * (((-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-2) * x 4 + x 5) * ((-1) * x 0 + (2) * x 2)) + (-1:ℝ) * plucker0 x = -(x 0 * x 0) := by
    unfold plucker0
    ring
  rw [hP0] at he
  simp only [mul_zero,add_zero] at he
  rw [he] at hsum
  have hp : 0 < x 0 := by
    have hh := hpos 0 1 2 (by decide) (by decide)
    change 0 < (0:ℝ) + x 0 + 0 at hh
    linarith only [hh]
  nlinarith only [hsum,sq_pos_of_pos hp]

theorem close_012 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hG0 : Gate x 0 2 4)
    (_hG1 : Gate x 1 3 0)
    (hG2 : Gate x 2 5 1)
    : False := by
  have g0 : 0 ≤ (x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 0 (Or.inl rfl) 5).2
    change 0 ≤ (((0:ℝ) + x 5 + (0:ℝ)) + (((0:ℝ) + (-x 6) + (0:ℝ)) + ((0:ℝ) + (-x 9) + (0:ℝ)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) := by
    have hh := (hG0 1 (Or.inr rfl) 5).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + ((x 3 + (-x 6) + (-x 0)) + (x 3 + (-x 9) + (-x 2)))) at hh
    linarith only [hh]
  have g2 : 0 ≤ (x 2 + (-1) * x 3 + (-2) * x 5 + (2) * x 6 + (-1) * x 9) := by
    have hh := (hG2 2 (Or.inl rfl) 4).1
    change 0 ≤ ((x 6 + (-x 3) + x 0) - ((x 5 + x 9 + (-x 6)) + (x 5 + (-x 2) + x 0))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (1/2:ℝ) * (x 5 + (-1) * x 6 + (-1) * x 9) + (1/6:ℝ) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) + (1/3:ℝ) * (x 2 + (-1) * x 3 + (-2) * x 5 + (2) * x 6 + (-1) * x 9) := by
    exact add_nonneg (add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g0)) (mul_nonneg (by norm_num : 0 ≤ (1/6:ℝ)) g1)) (mul_nonneg (by norm_num : 0 ≤ (1/3:ℝ)) g2)
  have he : (1/2:ℝ) * (x 5 + (-1) * x 6 + (-1) * x 9) + (1/6:ℝ) * ((-2) * x 2 + (2) * x 3 + x 5 + (-1) * x 6 + (-1) * x 9) + (1/3:ℝ) * (x 2 + (-1) * x 3 + (-2) * x 5 + (2) * x 6 + (-1) * x 9) = -(x 9) := by
    ring
  rw [he] at hsum
  have hp := hpos 0 4 5 (by decide) (by decide)
  change 0 < ((0:ℝ) + x 9 + (0:ℝ)) at hp
  linarith only [hsum,hp]

theorem close_02 (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hG0 : Gate x 0 2 4)
    (hG1 : Gate x 1 4 0)
    : False := by
  have g0 : 0 ≤ ((-2) * x 2 + x 5) := by
    have hh := (hG0 1 (Or.inr rfl) 0).2
    change 0 ≤ ((x 0 + x 5 + (-x 2)) + (((0:ℝ) + (0:ℝ) + (-x 0)) + ((0:ℝ) + (0:ℝ) + (-x 2)))) at hh
    linarith only [hh]
  have g1 : 0 ≤ ((-2) * x 0 + (2) * x 2 + (-1) * x 5) := by
    have hh := (hG1 1 (Or.inl rfl) 2).1
    change 0 ≤ ((x 2 + (0:ℝ) + (0:ℝ)) - ((x 0 + x 5 + (-x 2)) + (x 0 + (0:ℝ) + (0:ℝ)))) at hh
    linarith only [hh]
  have hsum : 0 ≤ (1/2:ℝ) * ((-2) * x 2 + x 5) + (1/2:ℝ) * ((-2) * x 0 + (2) * x 2 + (-1) * x 5) := by
    exact add_nonneg ((mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g0)) (mul_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) g1)
  have he : (1/2:ℝ) * ((-2) * x 2 + x 5) + (1/2:ℝ) * ((-2) * x 0 + (2) * x 2 + (-1) * x 5) = -(x 0) := by
    ring
  rw [he] at hsum
  have hp := hpos 0 1 2 (by decide) (by decide)
  change 0 < ((0:ℝ) + x 0 + (0:ℝ)) at hp
  linarith only [hsum,hp]
/-- A short pair CE on AB is incompatible with the actual three
candidate gates on BC, CD and DE. This proof is the finite structural
decision tree: six branch points, nine linear and four rank-two leaves.
Each leaf is an exact nonnegative polynomial identity over ℝ.
No point coordinates or coordinate grid are enumerated. -/
theorem short_first_impossible (x : Fin 10 → ℝ)
    (hpos : ∀ i j k : Fin 6, i<j → j<k → 0<areaCoord x i j k)
    (hP0 : plucker0 x=0) (hP1 : plucker1 x=0) (hP2 : plucker2 x=0)
    (hP3 : plucker3 x=0) (hP4 : plucker4 x=0)
    (hG0 : Gate x 0 2 4) (h1 : Choice x 1) (h2 : Choice x 2) (h3 : Choice x 3) : False := by
  rcases h1 with hG1|hG1|hG1
  ·
    rcases h2 with hG2|hG2|hG2
    ·
      rcases h3 with hG3|hG3|hG3
      ·
        exact close_0000 x hpos hG0 hG1 hG2 hG3
      ·
        exact close_0001 x hpos hP0 hP1 hP2 hP3 hP4 hG0 hG1 hG2 hG3
      ·
        exact close_0002 x hpos hG0 hG1 hG2 hG3
    ·
      rcases h3 with hG3|hG3|hG3
      ·
        exact close_0010 x hpos hG0 hG1 hG2 hG3
      ·
        exact close_0011 x hpos hP0 hP1 hP2 hP3 hP4 hG0 hG1 hG2 hG3
      ·
        exact close_0012 x hpos hG0 hG1 hG2 hG3
    ·
      exact close_002 x hpos hG0 hG1 hG2
  ·
    rcases h2 with hG2|hG2|hG2
    ·
      exact close_010 x hpos hG0 hG1 hG2
    ·
      rcases h3 with hG3|hG3|hG3
      ·
        exact close_0110 x hpos hG0 hG1 hG2 hG3
      ·
        exact close_0111 x hpos hP0 hP1 hP2 hP3 hP4 hG0 hG1 hG2 hG3
      ·
        exact close_0112 x hpos hP0 hP1 hP2 hP3 hP4 hG0 hG1 hG2 hG3
    ·
      exact close_012 x hpos hG0 hG1 hG2
  ·
    exact close_02 x hpos hG0 hG1

#print axioms close_0000
#print axioms close_0001
#print axioms close_0002
#print axioms close_0010
#print axioms close_0011
#print axioms close_0012
#print axioms close_002
#print axioms close_010
#print axioms close_0110
#print axioms close_0111
#print axioms close_0112
#print axioms close_012
#print axioms close_02
#print axioms short_first_impossible
end
end HexagonShortCertificate
