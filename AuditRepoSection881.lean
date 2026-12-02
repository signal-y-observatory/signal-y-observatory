import SignalY.AffineLockedLattice
namespace SignalY.ExtensionIntervalAudit
-- Reuse the finite residue model from Section 880.
def vectors : List Nat := List.range 16
def members (s : Nat) : List Nat := vectors.filter (fun i => s.testBit i)
def subgroup (s : Nat) : Bool :=
  s.testBit 0 && (members s).all (fun a => (members s).all (fun b => s.testBit (a ^^^ b)))
def subgroups : List Nat := (List.range 65536).filter subgroup
def dimension (s : Nat) : Nat := Nat.log2 (members s).length
def included (s t : Nat) : Bool := (s &&& t) == s
def intermediates (s t : Nat) : List Nat :=
  subgroups.filter (fun u => included s u && included u t && dimension u == dimension s + 1)
def intervalOK (s t : Nat) : Bool :=
  if included s t && dimension t == dimension s + 2 then
    (intermediates s t).length == 3
  else true
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem three_intermediate_subgroups :
    subgroups.all (fun s => subgroups.all (intervalOK s)) = true := by native_decide
def maximalChains : List (Nat × Nat × Nat) :=
  (subgroups.filter (fun s => dimension s == 1)).flatMap (fun a =>
    (subgroups.filter (fun s => dimension s == 2 && included a s)).flatMap (fun b =>
      (subgroups.filter (fun s => dimension s == 3 && included b s)).map (fun c => (a,b,c))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem maximal_chain_count : maximalChains.length = 315 := by native_decide
#print axioms three_intermediate_subgroups
#print axioms maximal_chain_count
end SignalY.ExtensionIntervalAudit