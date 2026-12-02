import SignalY.ElectronAllocation
namespace SignalY.PeriodicFilling
open SignalY.ElectronShell SignalY.ElectronAllocation
 structure Subshell where
  n : Nat
  l : Nat
  valid : l < n
 def key (s : Subshell) : Nat × Nat := (s.n+s.l,s.n)
 def capacity (s : Subshell) : Nat := subshellCapacity s.l
 theorem key_identity (a b : Subshell) (h : key a = key b) : a = b := by
  have hn : a.n = b.n := congrArg Prod.snd h
  have hs : a.n+a.l = b.n+b.l := congrArg Prod.fst h
  have hl : a.l = b.l := by omega
  cases a; cases b; simp_all
 def configuration (e : Nat) (ss : List Subshell) : List Nat := fill e (ss.map capacity)
 theorem configuration_shape (e : Nat) (ss : List Subshell) : (configuration e ss).length = ss.length := by
  unfold configuration
  rw [shape,List.length_map]
 theorem configuration_conservation (e : Nat) (ss : List Subshell) : (configuration e ss).sum + leftover e (ss.map capacity) = e := recursive_conservation e _
end SignalY.PeriodicFilling