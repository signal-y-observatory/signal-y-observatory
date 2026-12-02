import SignalY.AffineLockedLattice
namespace SignalY.ExtensionIntervalAudit

-- Finite binary residue model: bit i records membership of vector i in F_2^4.
def vectors : List Nat := List.range 16
def members (s : Nat) : List Nat := vectors.filter (fun i => s.testBit i)
def subgroup (s : Nat) : Bool :=
  s.testBit 0 && (members s).all (fun a => (members s).all (fun b => s.testBit (a ^^^ b)))
def subgroups : List Nat := (List.range 65536).filter subgroup
def merge (s t : Nat) : Nat :=
  (members s).foldl (fun acc a =>
    (members t).foldl (fun acc b => acc ||| (1 <<< (a ^^^ b))) acc) 0
def dimension (s : Nat) : Nat := Nat.log2 (members s).length
def dimIdentity (s t : Nat) : Bool :=
  dimension (merge s t) + dimension (s &&& t) == dimension s + dimension t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem binary_subgroup_count : subgroups.length = 67 := by native_decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem binary_dimension_certificate :
    subgroups.all (fun s => subgroups.all (dimIdentity s)) = true := by native_decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem binary_size_certificate :
    subgroups.all (fun s => (members s).length == 2 ^ dimension s) = true := by native_decide

#print axioms binary_subgroup_count
#print axioms binary_dimension_certificate
#print axioms binary_size_certificate
end SignalY.ExtensionIntervalAudit
