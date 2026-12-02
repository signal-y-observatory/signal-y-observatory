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
namespace SignalY.ExtensionIntervalAudit
abbrev Chain := Nat × Nat × Nat
def adjacent (a b : Chain) : Bool :=
  (if a.1 == b.1 then 0 else 1) +
  (if a.2.1 == b.2.1 then 0 else 1) +
  (if a.2.2 == b.2.2 then 0 else 1) == (1 : Nat)
def grow (all reached : List Chain) : List Chain :=
  all.filter (fun c => reached.contains c || reached.any (fun d => adjacent d c))
def reach (all : List Chain) : Nat → List Chain → List Chain
  | 0, reached => reached
  | n+1, reached => reach all n (grow all reached)
def rootChain : Chain := (3,15,255)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem root_valid : maximalChains.contains rootChain = true := by native_decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chain_connectivity_certificate :
    maximalChains.all (fun c => (reach maximalChains 6 [rootChain]).contains c) = true := by native_decide
theorem adjacency_symmetric (a b : Chain) : adjacent a b = adjacent b a := by
  simp [adjacent, BEq.comm]
#print axioms root_valid
#print axioms chain_connectivity_certificate
#print axioms adjacency_symmetric
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
-- Section 886: derive adjacency exclusively from the retained subgroup positions.
def chainArray : Array Chain := maximalChains.toArray
def neighborMasks : Array Nat :=
  chainArray.map (fun c =>
    (List.range chainArray.size).foldl (fun mask i =>
      if adjacent c chainArray[i]! then mask ||| (1 <<< i) else mask) 0)
def reachMaskStep (neighbors : Array Nat) (mask : Nat) : Nat :=
  (List.range neighbors.size).foldl (fun acc i =>
    if mask.testBit i then acc ||| neighbors[i]! else acc) mask
def reachMask (neighbors : Array Nat) : Nat → Nat → Nat
  | 0, mask => mask
  | n+1, mask => reachMask neighbors n (reachMaskStep neighbors mask)
def fullMask : Nat := (1 <<< chainArray.size) - 1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem distance_upper_six :
    (List.range chainArray.size).all
      (fun i => reachMask neighborMasks 6 (1 <<< i) == fullMask) = true := by native_decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem distance_lower_six :
    (List.range chainArray.size).any
      (fun i => reachMask neighborMasks 5 (1 <<< i) != fullMask) = true := by native_decide
#print axioms distance_upper_six
#print axioms distance_lower_six
end SignalY.ExtensionIntervalAudit
