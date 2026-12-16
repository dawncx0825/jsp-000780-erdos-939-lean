import Bands
import Delta780
import Bridge780

namespace Erdos939
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber

theorem delta780_bonus {t : ℕ} (ht : 0 < t) (ft : Nat.Full 4 t) : Bonus t (delta780 t) :=
  bonus_of_cofactor (toValuation ht ft) (delta780_spec t) (delta780_small t) ht

variable {a b n m : ℕ}

private theorem orient (ha : 0 < a) (hab : a < b) (co : Nat.Coprime a b) :
    PrimitiveSum a b (a+b) :=
  ⟨ha, ha.trans hab, by omega, co, Nat.coprime_add_self_right.mpr co.symm,
      Nat.coprime_self_add_right.mpr co, .inr (.inr rfl)⟩

theorem weighted_bound (g : Global Shape.Local)
    (ha : 0 < a) (hab : a < b) (co : Nat.Coprime a b)
    (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b)) :
    (a+b)*(delta780 (a+b))^2 < 2^74 ∧ b*(delta780 b)^2 < 2^91 := by
  have h := orient ha hab co
  have f := toValuation ha fa
  have j := toValuation h.b_pos fb
  have k := toValuation h.c_pos fc
  exact ⟨weighted_c_lt g h.cab k f j rfl (delta780_bonus h.c_pos fc),
    weighted_middle g h.bac j f k rfl hab.le (delta780_bonus h.b_pos fb)⟩

theorem weighted_band {R : ℝ} (g : Global Shape.Local)
    (ha : 0 < a) (hab : a < b) (co : Nat.Coprime a b)
    (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b))
    (table : Band n m R) (le : n*a ≤ b) :
    (a+b)*(delta780 (a+b))^2 < 2^m ∧ b*(delta780 b)^2 < 2^m := by
  have h := orient ha hab co
  exact (both g h (toValuation ha fa) (toValuation h.b_pos fb) (toValuation h.c_pos fc)
    rfl le (delta780_bonus h.b_pos fb) (delta780_bonus h.c_pos fc) table).symm

#print axioms weighted_bound
#print axioms weighted_band
#print axioms OAI.NumberTheory.Beal.Cyclic.Fiber.band1155
end Erdos939
