import SignalY
namespace ExternalAudit021
 def entries : List (List Bool) -> List (List Nat × Bool)
 | [] => [([],false)]
 | xs::rest => (false::xs).zipIdx |>.flatMap (fun (b,i) => (entries rest).map (fun (q,v) => (i::q,b != v)))
 def responses : List (List Bool) -> List Bool
 | [] => [false]
 | xs::rest => (false::xs).flatMap (fun b => (responses rest).map (fun v => b != v))
 theorem zip_projection (xs : List Bool) (n : Nat) : (xs.zipIdx n).map Prod.fst = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [List.zipIdx,ih]
 theorem response_projection (xs : List (List Bool)) : (entries xs).map Prod.snd = responses xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [entries,responses,List.map_flatMap,List.map_map]
    rw [← ih]
    simp only [List.map_map]
    calc
      _ = ((false::x).zipIdx.map Prod.fst).flatMap (fun b => (entries xs).map (fun v => b != v.2)) := by rw [List.flatMap_map]; rfl
      _ = _ := by rw [zip_projection]; rfl
#print axioms response_projection
end ExternalAudit021