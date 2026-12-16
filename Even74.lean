import Rows74
namespace Erdos939.Cover
open Erdos939.C62

def keepEven (u : Nat) := Nat.beq (Nat.gcd (u / Nat.gcd u (P*2)) (P*2)) 1

theorem keepEven_ok {u : Nat} (hu : Squarefree u) : keepEven u = true :=
  Nat.beq_eq.mpr (Nat.coprime_div_gcd_of_squarefree hu (by decide : P*2 ≠ 0)).gcd_eq_one

def allFactors : List (Nat × Nat) :=
  let m := 2^74-1
  (roots780 7 m).flatMap fun w =>
  (roots780 6 (m/w^7)).flatMap fun z =>
  ((roots780 5 (m/(z^6*w^7))).filter fun y => keepEven (y*z*w)).map fun y =>
    (y^5*(z^6*w^7),y*z^2*w^3)

def evenWeight (s : Nat) := if s=0 then 2^222-1 else 2^79-1

def baseCap (s c d : Nat) := min (height s / c) (evenWeight s / (c*d^2))

def scale (c cap : Nat) : Nat × Nat :=
  if Nat.beq (Nat.mod c 16) 0 then (c/16,cap) else (c,cap/16)

def evenFamilies (s : Nat) :=
  (allFactors.map fun p => scale p.1 (baseCap s p.1 p.2)).filter fun p => Nat.ble 1 p.2

private theorem allFactors_ok {y z w : Nat} (hy : 0<y) (hz : 0<z) (hw : 0<w)
    (hs : Squarefree (y*z*w)) (hc : y^5*(z^6*w^7) ≤ 2^74-1) :
    (y^5*(z^6*w^7),y*z^2*w^3) ∈ allFactors := by
  have h2 := (Nat.le_mul_of_pos_left _ (by positivity : 0<y^5)).trans hc
  have h3 := (Nat.le_mul_of_pos_left _ (by positivity : 0<z^6)).trans h2
  exact List.mem_flatMap.mpr ⟨w,roots780_complete (by decide) hw h3,List.mem_flatMap.mpr
    ⟨z,roots780_complete (by decide) hz ((Nat.le_div_iff_mul_le (by positivity)).mpr h2),
     List.mem_map.mpr ⟨y,List.mem_filter.mpr
       ⟨roots780_complete (by decide) hy ((Nat.le_div_iff_mul_le (by positivity)).mpr hc),
        keepEven_ok hs⟩,rfl⟩⟩⟩

theorem scale_ok {x c cap : Nat} (hx : 0<x) (hcap : x^4 ≤ cap)
    (ev : 16 ∣ x^4*c) :
    ∃ u : Nat, 0<u ∧ u^4 ≤ (scale c cap).2 ∧ x^4*c/16 = (scale c cap).1*u^4 := by
  unfold scale
  split
  · rename_i hc
    obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hc)
    refine ⟨x,hx,hcap,?_⟩
    dsimp
    rw [show x^4*(16*q)=16*(q*x^4) by ring,Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_div_cancel_left _ (by decide)]
  · rename_i hc
    have hx2 : x%2=0 := by
      by_contra hh
      have he := Nat.mod_eq_zero_of_dvd ev
      rw [Nat.mul_mod, fourth_one (by omega : x%2=1),one_mul,Nat.mod_mod] at he
      exact hc (Nat.beq_eq.mpr he)
    obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero hx2
    rw [mul_pow,show (2:Nat)^4=16 by decide] at hcap
    refine ⟨u,by omega,(Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm];exact hcap),?_⟩
    dsimp
    rw [show (2*u)^4*c=16*(c*u^4) by ring,Nat.mul_div_cancel_left _ (by decide)]

theorem even_cover {e s : Nat} (he : 0<e) (f : Nat.Full 4 e) (ev : 16 ∣ e)
    (h : e ≤ height s) (hwgt : e*delta780 e^2 ≤ evenWeight s) :
    ∃ p ∈ evenFamilies s, ∃ x : Nat, 0<x ∧ x^4 ≤ p.2 ∧ e/16=p.1*x^4 := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hs,eq,hd⟩ := full4_decompose_delta he f
  rw [eq] at h ev ⊢
  rw [hd,eq,mul_assoc] at hwgt
  have lim : height s ≤ 2^74-1 := by unfold height; split <;> decide
  have hc := (Nat.le_mul_of_pos_left _ (by positivity : 0<x^4)).trans (h.trans lim)
  have hlim : x^4 ≤ baseCap s (y^5*(z^6*w^7)) (y*z^2*w^3) :=
    le_min ((Nat.le_div_iff_mul_le (by positivity)).mpr h)
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hwgt)
  obtain ⟨u,hu,hl,heq⟩ := scale_ok hx hlim ev
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,allFactors_ok hy hz hw hs hc,rfl⟩,
    Nat.ble_eq.mpr (Nat.lt_of_lt_of_le (by positivity : 0<u^4) hl)⟩,u,hu,hl,heq⟩

#print axioms scale_ok
#print axioms even_cover
end Erdos939.Cover
