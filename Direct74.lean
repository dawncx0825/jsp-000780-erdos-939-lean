import Combine74
namespace Erdos939.Cover
open OAI.NumberTheory.Beal.Cyclic

/-- s=0 for the smaller even summand and s=1 for the larger.
    x is the odd summand, y is the sum, d is the even summand divided by 16. -/
def Direct : Prop :=
  ∀ s : Nat, s ≤ 1 → ∀ r : Nat, r<16 → r%2=1 →
  ∀ t u : Nat, t ≤ 2 → u ≤ 2 → t=2 ∨ u=2 →
  ∀ x ∈ values (1-s) r t, ∀ y ∈ values 2 r u,
  ∀ d : Nat, 16*d < 2^74 → Nat.Full 4 (16*d) →
  0<x → 0<d → y=x+16*d → x.Coprime y →
    (s=0 → 16*d<x) → (s=1 → x<16*d) → False

set_option maxHeartbeats 800000 in
theorem direct_exclusion (sq : SquareCase) (rem : Direct)
    {e q s : Nat} (hs : s≤1) (he : 0<e) (hq : 0<q) (hc : e.Coprime q)
    (fe : Nat.Full 4 e) (fq : Nat.Full 4 q) (fy : Nat.Full 4 (e+q))
    (ev : 16 ∣ e) (oq : q%2=1)
    (lq : q ≤ height (1-s)) (wq : q*delta780 q^2 ≤ weight (1-s))
    (wy : (e+q)*delta780 (e+q)^2 < 2^74)
    (small : s=0 → e<q) (large : s=1 → q<e) : False := by
  have ey : (e+q)%2=1 := by omega
  have ly := (Nat.le_mul_of_pos_right (e+q)
    (by have := delta780_pos (by omega : 0<e+q); positivity : 0<delta780 (e+q)^2)).trans_lt wy
  obtain ⟨t,ht,xt,st,_⟩ := cover oq fq lq wq
  obtain ⟨u,hu,yu,su,_⟩ := cover (s:=2) ey fy (by change e+q ≤ 2^74-1;omega)
      (by change (e+q)*delta780 (e+q)^2 ≤ 2^74-1;omega)
  have nt : t=2 ∨ u=2 := by
    by_contra! f
    obtain ⟨v,hv⟩ := st f.1
    obtain ⟨w,hw⟩ := su f.2
    exact sq he hq hc fe fq fy hw hv (by omega)
  rw [show (e+q)%16=q%16 by omega] at yu
  have a : e=16*(e/16) := (Nat.mul_div_cancel' ev).symm
  have g := rem s hs (q%16) (by omega) (by omega) t u ht hu nt q
    (by rw [values_eq];exact xt) (e+q) (by rw [values_eq];exact yu) (e/16)
    (by omega) (by rw [←a];exact fe)
  exact g hq (by omega) (by omega) (Nat.coprime_add_self_right.mpr hc.symm)
    (by rw [←a]; exact small) (by rw [←a]; exact large)

private theorem tinyWeight {a : Nat} (ha : 0<a) (h : a<2^73) :
    a*delta780 a^2 ≤ 2^222-1 := by
  have hd : delta780 a ≤ a := Nat.le_of_dvd ha ⟨_,delta780_spec a⟩
  have hh : a*delta780 a^2 ≤ a^3 := by
    rw [show a^3=a*a^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
  have := hh.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mpr h)
  omega

set_option maxHeartbeats 800000 in
theorem direct_close (g : Global Shape.Local) (even : EvenC) (sq : SquareCase) (rem : Direct) :
    ¬ Triple := by
  rintro ⟨a,b,ha,hab,co,fa,fb,fc⟩
  have hb := ha.trans hab
  by_cases ev : 2 ∣ a+b
  · exact even ha hab co fa fb fc ev
  obtain ⟨cw,bw⟩ := weighted_bound g ha hab co fa fb fc
  have h := (Nat.le_mul_of_pos_right (a+b)
    (by have := delta780_pos (by omega : 0<a+b); positivity : 0<delta780 (a+b)^2)).trans_lt cw
  have aw := tinyWeight ha (by omega)
  by_cases ea : 2 ∣ a
  · have he := fa 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ea,ha.ne'⟩)
    exact direct_exclusion (s:=0) sq rem (by decide) ha hb co fa fb fc he (by omega)
      (by change b≤2^74-1;omega)
      (by change b*delta780 b^2≤2^91-1;omega) cw (by omega) (by omega)
  · have eb : 2 ∣ b := by omega
    have he := fb 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,eb,hb.ne'⟩)
    rw [add_comm] at fc cw
    exact direct_exclusion (s:=1) sq rem (by decide) hb ha co.symm fb fa fc he (by omega)
      (by change a≤2^73-1;omega) aw cw (by omega) (by omega)

#print axioms direct_exclusion
#print axioms direct_close
end Erdos939.Cover
