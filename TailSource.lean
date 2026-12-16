import TailData
import Row0R1T2

namespace Erdos939.Large1
open Erdos939.Cover
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem fromOdd : ((values 0 1 2).filter (fun x => Nat.blt (2^72) x)) =
    parts.flatten := by
  rw [checkedRow0R1T2,Row0R1T2,List.filter_flatten]
  apply beq_iff_eq.mp
  decide +kernel

theorem in_tail {x : Nat} (hx : x ∈ values 0 1 2) (h : 2^72<x) : x ∈ parts.flatten := by
  rw [←fromOdd]
  exact List.mem_filter.mpr ⟨hx,Nat.blt_eq.mpr h⟩
#print axioms in_tail
end Erdos939.Large1
