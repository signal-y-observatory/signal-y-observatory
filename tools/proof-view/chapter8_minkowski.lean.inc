/- Appended after the first two Chapter 8 cases and the Lorentz sources. -/
namespace SignalY.ProofView.Chapter8Minkowski
open scoped Matrix
open PhysicsLorentzIntervals PhysicsFrameInvariant PhysicsRotatingFrames
open SignalY.ProofView.Chapter8Relative (A B)
open SignalY.ProofView.Chapter8Rotating (framed same_named_pair)

def embed (ct : ℝ) (p : ℝ × ℝ) : Event := ![ct, p.1, p.2, 0]
noncomputable def leftEvent (theta t ct : ℝ) : Event := embed ct (framed theta (0, 0) (A t))
noncomputable def rightEvent (theta t ct : ℝ) : Event := embed ct (framed theta (0, 0) (B t))
noncomputable def delta (theta t ct : ℝ) : Event := rightEvent theta t ct - leftEvent theta t ct

theorem same_pair_lift (theta t ct : ℝ) :
    delta theta t ct = embed 0 (planarTurn theta (2, 0)) := by
  have h := same_named_pair theta t (0, 0)
  funext i
  fin_cases i
  · simp [delta, leftEvent, rightEvent, embed]
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · simp [delta, leftEvent, rightEvent, embed]

theorem unboosted_readout (t ct : ℝ) : delta 0 t ct = ![0, 2, 0, 0] := by
  rw [same_pair_lift]
  simp [planarTurn, embed]

theorem boosted_readout (t ct : ℝ) : boost *ᵥ delta 0 t ct = ![-3/2, 5/2, 0, 0] := by
  rw [unboosted_readout]
  funext i
  fin_cases i <;> norm_num [boost, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem same_signed_interval (t ct : ℝ) :
    interval (boost *ᵥ delta 0 t ct) = interval (delta 0 t ct) ∧
      interval (delta 0 t ct) = -4 := by
  refine ⟨interval_preserved boost_is_lorentz _, ?_⟩
  rw [unboosted_readout]
  norm_num [interval_coordinates]

theorem inverse_recovers_difference (theta t ct : ℝ) :
    (eta * boostᵀ * eta) *ᵥ (boost *ᵥ delta theta t ct) = delta theta t ct :=
  recover_displacement boost_is_lorentz _

theorem inverse_recovers_events (theta t ct : ℝ) (offset : Event) :
    (eta * boostᵀ * eta) *ᵥ (frame boost offset (leftEvent theta t ct) - offset) =
      leftEvent theta t ct ∧
    (eta * boostᵀ * eta) *ᵥ (frame boost offset (rightEvent theta t ct) - offset) =
      rightEvent theta t ct :=
  ⟨recover_event boost_is_lorentz offset _, recover_event boost_is_lorentz offset _⟩

theorem zero_interval_does_not_select_event_difference :
    ∃ r s : Event, 0 < r 0 ∧ s 0 < 0 ∧ interval r = 0 ∧ interval s = 0 :=
  future_and_past_null_share_interval

end SignalY.ProofView.Chapter8Minkowski
#print axioms SignalY.ProofView.Chapter8Minkowski.same_pair_lift
#print axioms SignalY.ProofView.Chapter8Minkowski.unboosted_readout
#print axioms SignalY.ProofView.Chapter8Minkowski.boosted_readout
#print axioms SignalY.ProofView.Chapter8Minkowski.same_signed_interval
#print axioms SignalY.ProofView.Chapter8Minkowski.inverse_recovers_difference
#print axioms SignalY.ProofView.Chapter8Minkowski.inverse_recovers_events
#print axioms SignalY.ProofView.Chapter8Minkowski.zero_interval_does_not_select_event_difference
#eval ("SY_CH8_MINKOWSKI_LIVE_OK" : String)
