import SqCore
import SqLists

namespace SqLite
theorem safe {t e : ℕ} (ht : t ∈ Erdos939.SquarePair.odds)
    (he : e ∈ Erdos939.SquarePair.evens)
    (h : Erdos939.SquarePair.Possible t e) : raw t e = false := by
  have ot := beq_iff_eq.mp (List.mem_filter.mp ht).2
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp he
  have ez := beq_iff_eq.mp (List.mem_filter.mp hz).2
  have hu : 0 < t+e := by omega
  have hv : 0 < Erdos939.SquarePair.distance t e := by
    unfold Erdos939.SquarePair.distance;omega
  obtain ⟨d,x,hd,hx,hs,hb⟩ := h.shape
  have sh := Erdos939.SquarePair.shape_ok (by omega : (t+e)%2=1) hd hx hs hb
  have gp : (decide (t < 2^30) || decide (e < 2^30)) = true := by
    simpa using (min_lt_iff.mp h.gap)
  have hc := Nat.mod_eq_zero_of_dvd (prod_square hu hv h.left h.right)
  have e' : distance t e = Erdos939.SquarePair.distance t e := rfl
  simp only [raw,e',hc,h.cap,decide_true,gp,h.cop.gcd_eq_one,congr_search,sh,beq_self_eq_true]
  rfl


private theorem mem_move {α : Type} {x y : List α} (eq : x = y) {t : α} (ht : t ∈ y) :
    t ∈ x := eq.symm ▸ ht

theorem conclude (ok : run ts es = true) : Erdos939.SquarePair.Finite := by
  intro t ht e he h
  have r := raw_of_run ok (mem_move odd_eq ht) (mem_move even_eq he)
  exact Bool.noConfusion (r.symm.trans (safe ht he h))

#print axioms conclude
end SqLite
