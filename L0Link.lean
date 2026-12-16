import L0Shapes
import Even74

namespace Erdos939.Large0
set_option maxHeartbeats 2000000

theorem in_domain {e : Nat} (h : 0 < e) (f : Nat.Full 4 e)
    (ev : 16 ∣ e) (b : e < 2^73) :
    ∃ p ∈ domain, ∃ a : Nat, 0<a ∧ a ≤ p.2 ∧ e/16 = p.1*a^4 := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hs,ex,_⟩ := full4_decompose_delta h f
  let q := z^6*w^7
  let c := y^5*q
  have he : e=x^4*c := ex
  have cq : 0 < q := by unfold q; positivity
  have cc : 0 < c := by unfold c; positivity
  have eb : e ≤ cap := by unfold cap; omega
  have cb : c ≤ cap := (Nat.le_mul_of_pos_left _ (by positivity : 0<x^4)).trans
    (he ▸ eb : x^4*c ≤ cap)
  have qb : q ≤ cap := (Nat.le_mul_of_pos_left _ (by positivity : 0<y^5)).trans cb
  have wb : w^7 ≤ cap := (Nat.le_mul_of_pos_left _ (by positivity : 0<z^6)).trans qb
  have gh : (w,z) ∈ grid := by
    apply List.mem_flatMap.mpr
    exact ⟨w,upto_covers (by decide) hw wb,List.mem_map.mpr
      ⟨z,upto_covers (by decide) hz ((Nat.le_div_iff_mul_le (by positivity)).mpr qb),rfl⟩⟩
  have ef : 16 ∣ x^4 * c := he ▸ ev
  obtain ⟨a,ha,_,ea⟩ := Cover.scale_ok hx (le_refl (x^4)) ef
  have eq : e / 16 = coef c * a^4 := by
    rw [he]
    have co : (Cover.scale c (x^4)).1 = coef c := by
      unfold Cover.scale coef
      split <;> rfl
    rw [co] at ea
    exact ea
  have full : 16*coef c*a^4 = e := by
    rw [Nat.mul_assoc,←eq,Nat.mul_div_cancel' ev]
  have bd : 16*coef c ≤ cap := (Nat.le_mul_of_pos_right _ (by positivity : 0<a^4)).trans
    (full.le.trans eb)
  have ch : coef c ∈ cell (w,z) := by
    have ok : permitted (y*z*w) = true := Cover.keepEven_ok hs
    apply List.mem_filterMap.mpr
    refine ⟨y,upto_covers (by decide) hy ((Nat.le_div_iff_mul_le cq).mpr cb),?_⟩
    change (if permitted (y*z*w) && Nat.ble (16*coef c) cap then some (coef c) else none) = _
    rw [ok,Nat.ble_eq.mpr bd]
    rfl
  obtain ⟨k,hk,upper⟩ := represented _ gh _ ch
  refine ⟨(coef c,k),hk,a,ha,?_,eq⟩
  change a ≤ k
  by_contra! no
  have le := Nat.mul_le_mul_left (16*coef c) (Nat.pow_le_pow_left no 4)
  rw [full] at le
  exact Nat.not_lt.mpr (upper.trans le) b

#print axioms in_domain
end Erdos939.Large0
