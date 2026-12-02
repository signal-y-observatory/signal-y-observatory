import SignalY
namespace ExternalRelativityRational
def interval (t x : Rat) := t*t-x*x
def bt (a b t x : Rat) := a*t+b*x
def bx (a b t x : Rat) := b*t+a*x
theorem preserve (a b t x : Rat) (h : a*a-b*b=1) : interval (bt a b t x) (bx a b t x) = interval t x := by
  simp only [interval, bt, bx]
  grind
theorem recoverT (a b t x : Rat) (h : a*a-b*b=1) : bt a (-b) (bt a b t x) (bx a b t x) = t := by
  simp only [bt, bx]
  grind
theorem recoverX (a b t x : Rat) (h : a*a-b*b=1) : bx a (-b) (bt a b t x) (bx a b t x) = x := by
  simp only [bt, bx]
  grind
#print axioms preserve
#print axioms recoverT
#print axioms recoverX
end ExternalRelativityRational
