import SignalY
import SignalYExternal
import Audit
import SignalY.MigrationEquivalence

-- Single public verification entry point.
-- Importing a module checks its declarations on a clean build.
-- These reports expose transitive axioms; they are not an axiom allowlist.
#print axioms SignalY.Audit.recovery
#print axioms SignalY.Audit.composition
#print axioms SignalY.Audit.universal
#print axioms SignalY.Audit.projection_rejection
#print axioms IndependentTest.infinite_domain
#print axioms IndependentTest.collision_rejected
