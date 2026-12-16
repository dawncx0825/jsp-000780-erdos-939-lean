import LeftBase15
import Row1R15T2
import Row2R15T2
import Labels74
namespace Erdos939.Left15
open Erdos939.Cover
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

theorem sourceX : (values 1 15 2).filter small = baseX := by
  rw [checkedRow1R15T2,Row1R15T2,List.filter_flatten]
  apply beq_iff_eq.mp
  decide +kernel

theorem sourceY : values 2 15 2 = baseY := by
  rw [checkedRow2R15T2]
  apply beq_iff_eq.mp
  decide +kernel

theorem complete {qs : List Group} (all : covers baseY qs = true)
    (ready : ∀ q ∈ qs, matched baseX baseY q = true ∧ Good q) :
    Pending 0 (15,2,2) := by
  intro x hx y hy hit
  obtain ⟨d,lt,fe,hx0,hd,eq,co,l,_⟩ := hit
  have less := l rfl
  have base : y ∈ baseY := by rw [←sourceY];exact hy
  obtain ⟨b,h⟩ := (Bool.and_eq_true ..).mp (List.all_eq_true.mp all y base)
  obtain ⟨q,hq,hslot⟩ := List.any_eq_true.mp h
  have sub : x ∈ baseX := by
    rw [←sourceX]
    apply List.mem_filter.mpr
    have lt' := Nat.blt_eq.mp b
    exact ⟨hx,Nat.blt_eq.mpr (by omega)⟩
  have z := evaluate (ready q hq).1 (ready q hq).2 sub base hslot (by omega) (by omega) co
  rw [show y-x=16*d by omega, Strip.possible_ok (by omega) lt fe] at z
  exact Bool.false_ne_true z.symm
#print axioms sourceX
#print axioms sourceY
#print axioms complete
end Erdos939.Left15
