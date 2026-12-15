# Evidence for the witnessed finite flat

This checkout packages the finite flat replay, not the full Observatory
feature set or a manuscript release. Use Windows, Git with the public
baseline in history, the pinned Lean toolchain through Lake, and Rust
with Cargo.

The held claim is deliberately narrower than the README's general
architecture: in the finite ternary model, the step through a bounded flat is admitted only
when the admitted source belongs to the locked carrier and projects to
the exact parent. Absent evidence leaves the move gated, without
rewriting the established prefix.

| Claim | Lean evidence | Observatory evidence |
| --- | --- | --- |
| A supplied witness and one match admit the two-trit step; a lone match without the required witness does not. | [Witness intake: admission and the missing-witness case](witness_intake.lean) | `live_witness_gate_forms_only_the_checked_layer`: held B = 1, admissible A = 4, and four gated cases. |
| A shared projection does not substitute for the original source. | [recheckMove_iff and recheckMove_exact_word](../../SignalY/ProofViewEventuality.lean); [same-parent drill](alias_drill.lean) | `reverse_candidate_cannot_replace_the_retained_word`: 121 and 202 project to 40; the selected move admits only 202. |
| A step into a second flat uses the exact point and carrier produced by the first. | [join_iff and chain_keeps_origin](../../SignalY/ProofViewNestedGate.lean) | `reverse_nested_pairs_keep_both_witnesses`: 40 is admitted; 67 is gated even though both project to 13. |
| A withheld move stops that replay; the old receipt and supported prefix remain distinct from the unformed continuation. | [RouteTrace.extend_missing](../../SignalY/ProofViewEventuality.lean); [route-chain drill](route_chain_drill.lean) | `withheld_replay_stops_before_the_selected_move`: the replay keeps 202 → 40 and does not reach 1. |
| Finishing at the same value does not establish the same history. | [histories_are_distinct](route_chain_drill.lean): 202 → 40 → 13 → 1 differs from 202 → 40 → 1. | `terminal_eventuality_writes_bound_receipts` checks that saved routes refer to the Lean artifact used at execution. |
| Signed coordinates in the source window [-121, 121] preserve displacement at full width. Projection commutes with conversion to the parent window [-40, 40]; projection does not preserve all displacements. | [recover_source, recover_parent, displacement_preserved and projection_commutes](../../SignalY/ProofViewSignedWindow.lean), rechecked with trust zero and an axiom audit. | The signed view shows signed coordinates and word codes in separate fields. |
| The signed gate admits the retained source and exact parent together. A same-parent substitute or the right source paired with the wrong parent is gated. | [signed_gate_iff and same_parent_does_not_recover_source](../../SignalY/ProofViewSignedWindow.lean) | The live signed intake admits 81 and -81 under their respective locks, gates 0 under the lock of 81, and gates 81 paired with parent 1. |
| The held parent leaves exactly three signed possibilities, not three admitted members. | [parent_fiber_exact and signed_gate_with_band](../../SignalY/ProofViewSignedFiber.lean) | The signed window shows compatibility separately; the live check covers both parent endpoints and a wrong parent. |

From a clean Windows viewer checkout, run:

```powershell
powershell -NoProfile -File tools/proof-view/Verify-Layer-Eventuality.ps1
```

A successful run writes a new `receipt.json` and the individual logs
under `.lake/build/proof-view/layer-evidence-*/`. It binds the checks to
the source revision, pinned toolchain, compiled Lean artifact hashes,
and individual log hashes. A failure leaves logs but does not write a
completed receipt. The regular Rust suite also runs; the nine named
live checks are additional. The public README membership check reads
the pinned README and recovery theorem from Git history. It checks that
source 4 is admitted while 13, which shares its parent, stays gated.
Missing or changed source bytes gate the replay before Lean runs;
restoring the original bytes lets the archived receipt recheck. The parent-only archive drill verifies that
a reopen makes a fresh Lean check, keeps both saved files unchanged,
and rejects a record that attempts to add a witness. The signed Lean replay and the signed intake
have their own logs. The receipt certifies the checks in this run, not the other viewer panels.

The supported interactive entry is:

~~~powershell
cargo run --locked --manifest-path rust/Cargo.toml --bin proof_view -- --gui
~~~

Run the replay first to build the Lean obligations. For repository handoffs,
use the three checked fixtures at the checkout root:
[projection boundary](../../proof-view-projection-boundary.tsv),
[shared parent](../../proof-view-shared-parent.tsv), and
[recovery fiber](../../proof-view-recovery-fiber.tsv). The full walkthrough,
Tracework certificates, and manuscript-specific viewer handoffs are not
part of this release.

**Boundary:** Lean proves the stated finite propositions under their
formal inputs. The Rust tests exercise the viewer and its handling of
the Lean replies; they do not prove Rust/Lean equivalence. This record
does not certify arbitrary observations, the full manuscript, or
independent academic review.
