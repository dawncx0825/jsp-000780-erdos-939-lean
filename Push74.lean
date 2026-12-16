import Rows74
namespace Erdos939.Cover
open Erdos939.C62

def select (s r t : Nat) : List (Nat × Nat) :=
  let m := 2^74-1
  (roots 7 m).flatMap fun w =>
  (roots 6 (m/w^7)).flatMap fun z =>
  ((roots 5 (m/(z^6*w^7))).filter fun y =>
      let c := y^5*(z^6*w^7)
      let d := y*z^2*w^3
      (Nat.beq (tagOf y z w) t && Nat.beq (Nat.mod c 16) r &&
         Nat.ble 1 (window s c d)) && keep (y*z*w)).map fun y =>
      let c := y^5*(z^6*w^7)
      (c,window s c (y*z^2*w^3))

theorem push (s r t : Nat) : subset s r t = select s r t := by
  simp only [subset, factors, List.filter_flatMap, List.map_flatMap, List.filter_map,
    List.filter_filter, Function.comp_def, List.map_map, select]

#print axioms push
end Erdos939.Cover
