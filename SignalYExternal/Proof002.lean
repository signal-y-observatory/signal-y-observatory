import SignalY
namespace ExternalSubset
open Growth
 theorem meet_dist {A : Type} (s t u : A -> Prop) : meet s (join t u) = join (meet s t) (meet s u) := by
   funext x
   apply propext
   simp only [meet, join]
   exact and_or_left
 theorem join_dist {A : Type} (s t u : A -> Prop) : join s (meet t u) = meet (join s t) (join s u) := by
   funext x
   apply propext
   simp only [meet, join]
   exact or_and_left
 #print axioms meet_dist
 #print axioms join_dist
end ExternalSubset