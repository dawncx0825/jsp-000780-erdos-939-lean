import ab.Base15
import ab.Direct780
import Row0R15T2
import Row2R15T2

namespace Erdos939.Pack15
open Erdos939.Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem xeq : (values 0 15 2).filter trimmed = baseX := by
  rw [checkedRow0R15T2,Row0R15T2,List.filter_flatten]
  apply beq_iff_eq.mp
  decide +kernel

theorem yeq : values 2 15 2 = baseY := by
  rw [checkedRow2R15T2]
  apply beq_iff_eq.mp
  decide +kernel

private theorem by_rows {ys : List Nat}
    (sub : ∀ y ∈ ys, y ∈ baseY ∧ y < 2^67)
    (checked : ∀ x ∈ baseX, ∀ y ∈ ys, 2*x<y → x.Coprime y → Strip.possible (y-x) = false) :
    Strip.Clear 1 (values 0 15 2) ys := by
  intro x hx y hy hit
  obtain ⟨d,ht,hf,hp,hd,eq,co,_,big⟩ := hit
  have hd' := big rfl
  have bound := (sub y hy).2
  have tx : trimmed x = true := Nat.blt_eq.mpr (by omega)
  have hbx : x ∈ baseX := by rw [←xeq]; exact List.mem_filter.mpr ⟨hx,tx⟩
  have h := checked x hbx y hy (by omega) co
  rw [show y-x=16*d by omega, Strip.possible_ok (by omega) ht hf] at h
  exact Bool.false_ne_true h.symm

theorem group_clear {q : Group} (ok : Ready baseX baseY q) (cap : q.high ≤ 2^67) :
    Strip.Clear 1 (values 0 15 2) ((values 2 15 2).filter (slot q)) := by
  rw [yeq]
  apply by_rows
  · intro y hy
    obtain ⟨h,ht⟩ := List.mem_filter.mp hy
    simp only [slot,Bool.and_eq_true,Nat.blt_eq] at ht
    exact ⟨h,ht.1.2.trans_le cap⟩
  · intro x hx y hy lt co
    obtain ⟨h,ht⟩ := List.mem_filter.mp hy
    exact on_group ok hx h ht lt co

theorem full_clear {qs : List Group}
    (cover : covers baseY qs = true) (done : ∀ q ∈ qs, Ready baseX baseY q) :
    Strip.Clear 1 (values 0 15 2) (values 2 15 2) := by
  rw [yeq]
  apply by_rows
  · intro y hy
    exact ⟨hy,Nat.blt_eq.mp ((Bool.and_eq_true ..).mp (List.all_eq_true.mp cover y hy)).1⟩
  · intro x hx y hy lt co
    exact joined cover done hx hy lt co

#print axioms group_clear
#print axioms full_clear
end Erdos939.Pack15
