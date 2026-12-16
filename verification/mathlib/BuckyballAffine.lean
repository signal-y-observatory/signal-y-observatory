import Buckyball
import SignalYGraphBall
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SignalY.Buckyball

noncomputable def evaluate : QPhi →+ ℝ where
  toFun a := (a.1 : ℝ) + (a.2 : ℝ) * Real.goldenRatio
  map_zero' := by simp
  map_add' a b := by
    change ((a.1+b.1 : ℤ) : ℝ) + ((a.2+b.2 : ℤ) : ℝ) * Real.goldenRatio = _
    push_cast
    simp only [add_mul]
    ring

theorem evaluation_injective : Function.Injective evaluate := by
  intro a b h
  change (a.1 : ℝ) + (a.2 : ℝ)*Real.goldenRatio =
    (b.1 : ℝ) + (b.2 : ℝ)*Real.goldenRatio at h
  by_cases hs : a.2=b.2
  · apply Prod.ext
    · have hc : (a.1 : ℝ) = (b.1 : ℝ) := by
        rw [hs] at h
        linarith
      exact_mod_cast hc
    · exact hs
  · exfalso
    have hd : a.2-b.2 ≠ 0 := sub_ne_zero.mpr hs
    have hreal : ((a.2-b.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hd
    apply (irrational_iff_ne_rational _).mp Real.goldenRatio_irrational (b.1-a.1) (a.2-b.2) hd
    apply (eq_div_iff hreal).mpr
    push_cast
    linarith

theorem square_exact (a : QPhi) : evaluate (square a) = (evaluate a)^2 := by
  change ((a.1*a.1 + a.2*a.2 : ℤ) : ℝ) +
    ((2*a.1*a.2+a.2*a.2 : ℤ) : ℝ) * Real.goldenRatio = _
  change _ = ((a.1 : ℝ)+(a.2 : ℝ)*Real.goldenRatio)^2
  push_cast
  have hp : Real.goldenRatio^2 - Real.goldenRatio - 1 = 0 :=
    by linarith only [Real.goldenRatio_sq]
  calc _ = ((a.1 : ℝ)+(a.2 : ℝ)*Real.goldenRatio)^2 -
              (a.2 : ℝ)^2 * (Real.goldenRatio^2 - Real.goldenRatio - 1) := by ring
       _ = _ := by rw [hp, mul_zero, sub_zero]

noncomputable def coords (v : Vec) : ℝ × ℝ × ℝ :=
  (evaluate v.1 / 3, evaluate v.2.1 / 3, evaluate v.2.2 / 3)

theorem coordinates_injective : Function.Injective coords := by
  intro a b h
  have comp {x y : QPhi} (h : evaluate x / 3 = evaluate y / 3) : x = y :=
    evaluation_injective (by linarith)
  exact Prod.ext (comp (congrArg Prod.fst h))
    (Prod.ext (comp (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h))
      (comp (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h)))

def realSq (v : ℝ × ℝ × ℝ) : ℝ := v.1^2 + v.2.1^2 + v.2.2^2

theorem norm_is_exact (v : Vec) : realSq (coords v) = evaluate (normSq v) / 9 := by
  simp only [realSq, coords, normSq, map_add, square_exact]
  ring

theorem ideal_bond_squared_length (e : Corner × Corner) (he : e ∈ listedBonds) :
    realSq (coords (carbon e.2 - carbon e.1)) = (4 : ℝ) / 9 := by
  have h : normSq (carbon e.2 - carbon e.1) = (4,0) :=
    of_decide_eq_true (List.all_eq_true.mp fold_bonds_have_same_ideal_length e he)
  rw [norm_is_exact, h]
  change ((4 : ℝ) + (0 : ℝ) * Real.goldenRatio) / 9 = _
  simp

theorem existing_signal_y_record (a b : Corner) (t : Vec) :
    ∃ w : GraphBall.RecordedMove Unit 1,
      w.pair (fun _ => t+t+t) (carbon a) (carbon b-carbon a) =
        (fold (point a.1+t) (point a.2+t), fold (point b.1+t) (point b.2+t)) := by
  refine ⟨⟨[()], by decide⟩, ?_⟩
  rw [fold_translation, fold_translation]
  apply Prod.ext
  · simp [GraphBall.RecordedMove.pair, GraphBall.RecordedMove.anchor,
      NeighborhoodGrowth.displacement, carbon]
  · simp only [GraphBall.RecordedMove.pair, GraphBall.RecordedMove.anchor,
      NeighborhoodGrowth.displacement, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, carbon]
    abel

theorem coords_sub (x y : Vec) : coords (x-y) = coords x - coords y := by
  apply Prod.ext
  · simp [coords, sub_div]
  · apply Prod.ext <;> simp [coords, sub_div]

theorem ideal_bond_length_from_positions (e : Corner × Corner) (he : e ∈ listedBonds) :
    realSq (coords (carbon e.2) - coords (carbon e.1)) = (4 : ℝ) / 9 := by
  rw [← coords_sub]
  exact ideal_bond_squared_length e he

def cornerKey (a : Corner) : ℕ := 12*a.1.val + a.2.val

theorem undirected_bond_count :
    (listedBonds.filter fun e => decide (cornerKey e.1 < cornerKey e.2)).length = 90 := by decide

private theorem edge_symmetric : ∀ a b : Ico, edge a b = edge b a := by decide

private theorem fin_beq_comm : ∀ a b : Ico, (a == b) = (b == a) := by decide

set_option maxRecDepth 10000 in
theorem bond_symmetric_and_loop_free :
    (∀ a b : Corner, bond a b = bond b a) ∧
      ∀ a : Corner, a ∈ corners → bond a a = false := by
  constructor
  · intro a b
    rw [bond, bond, edge_symmetric b.2 a.2, fin_beq_comm b.1 a.2,
      fin_beq_comm b.2 a.1, fin_beq_comm b.1 a.1,
      Bool.and_comm (a.2 == b.1) (a.1 == b.2)]
  · decide

theorem concrete_scaled_lock : carbon (2,0) - carbon (0,2) = ((0,0),(2,0),(0,0)) := by decide

end SignalY.Buckyball

#print axioms SignalY.Buckyball.evaluation_injective
#print axioms SignalY.Buckyball.square_exact
#print axioms SignalY.Buckyball.coordinates_injective
#print axioms SignalY.Buckyball.norm_is_exact
#print axioms SignalY.Buckyball.ideal_bond_squared_length
#print axioms SignalY.Buckyball.existing_signal_y_record

#print axioms SignalY.Buckyball.coords_sub
#print axioms SignalY.Buckyball.ideal_bond_length_from_positions
#print axioms SignalY.Buckyball.undirected_bond_count
#print axioms SignalY.Buckyball.bond_symmetric_and_loop_free
#print axioms SignalY.Buckyball.concrete_scaled_lock
