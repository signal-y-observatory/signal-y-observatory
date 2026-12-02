import SignalY
namespace ExternalRelativity
def interval (t x : Int) := t*t-x*x
def boostT (a b t x : Int) := a*t+b*x
def boostX (a b t x : Int) := b*t+a*x
theorem interval_identity (a b t x : Int) : interval (boostT a b t x) (boostX a b t x) = (a*a-b*b)*interval t x := by
  simp only [interval, boostT, boostX]
  grind
#print axioms interval_identity
end ExternalRelativity
