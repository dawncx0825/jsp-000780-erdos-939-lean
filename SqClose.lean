import SqFinite
import Roots780

namespace Erdos939
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber

/-- The even summand is a. Its size relative to b is unrestricted. -/
theorem no_odd_square_pair780 {a b u v : ℕ} (g : Global Shape.Local)
    (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b))
    (eu : u^2 = a+b) (ev : v^2 = b) (even : 2 ∣ a) : False := by
  have caps := odd_square_caps780 g ha hb co fa fb fc eu ev even
  have hc : 0 < a+b := by omega
  have h : PrimitiveSum a b (a+b) :=
    ⟨ha,hb,hc,co,Nat.coprime_add_self_right.mpr co.symm,
      Nat.coprime_self_add_right.mpr co,.inr (.inr rfl)⟩
  have weight := weighted_c_lt g h.cab (toValuation hc fc) (toValuation ha fa)
    (toValuation hb fb) rfl (delta780_bonus hc fc)
  have co' : u.Coprime v := by
    have hp := h.bc.symm
    rw [←eu,←ev] at hp
    exact Nat.Coprime.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0))
      (Nat.Coprime.of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) hp)
  have hv : 0 < v := Nat.pos_of_ne_zero fun e => by rw [e] at ev; simp at ev; omega
  exact SquarePair.reduce SquarePair.complete ha hv co' fa (ev.symm ▸ fb)
    (eu.symm ▸ fc) (by rw [eu,ev]) even caps (eu.symm ▸ weight)

#print axioms no_odd_square_pair780
end Erdos939
