import SignalY.QuarkCharge
namespace SignalY.QuarkRecovery
open NuclearTransition QuarkCharge SignalY.CompressedTransport
theorem proton_recovery (a : Nucleus) : 2*upCount a-downCount a = 3*a.p := by
  simp [upCount,downCount]; omega
theorem neutron_recovery (a : Nucleus) : 2*downCount a-upCount a = 3*a.n := by
  simp [upCount,downCount]; omega
theorem faithful (a b : Nucleus) (hu : upCount a = upCount b) (hd : downCount a = downCount b) : a = b := by
  have hp := proton_recovery a
  have hq := proton_recovery b
  have hn := neutron_recovery a
  have hm := neutron_recovery b
  have ep : a.p = b.p := by omega
  have en : a.n = b.n := by omega
  cases a; cases b; simp_all
theorem packed_faithful (a b : Nucleus) (hu : pack (upCount a) = pack (upCount b)) (hd : pack (downCount a) = pack (downCount b)) : a = b := faithful a b (injective _ _ hu) (injective _ _ hd)
#print axioms proton_recovery
#print axioms neutron_recovery
#print axioms faithful
#print axioms packed_faithful
end SignalY.QuarkRecovery