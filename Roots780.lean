import DeltaSquare780
import Apply
import RootCaps

namespace Erdos939
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber

/-- a is the even summand, independent of the order of a and b. -/
theorem odd_square_caps780 {a b u v : ℕ} (g : Global Shape.Local)
    (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b))
    (eu : u^2 = a+b) (ev : v^2 = b) (even : 2 ∣ a) :
    u < 2^34 ∧ u-v < 2^31 := by
  have hc : 0 < a+b := by omega
  have h : PrimitiveSum a b (a+b) :=
    ⟨ha,hb,hc,co,Nat.coprime_add_self_right.mpr co.symm,
      Nat.coprime_self_add_right.mpr co,.inr (.inr rfl)⟩
  have f := toValuation ha fa
  have j := toValuation hb fb
  have k := toValuation hc fc
  have wc := weighted_c_lt g h.cab k f j rfl (delta780_bonus hc fc)
  have hd := delta780_pos hc
  have bc := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) wc
  have odd : ¬2 ∣ a+b := fun h2 =>
    Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes h.ac even h2)
  have hu : u < 2^34 := by
    by_contra! ge
    have small := root_cofactor g h f j k rfl eu ev even
      (delta780_bonus hb fb) (delta780_bonus hc fc) ge
    have dc := delta780_square_one odd eu ge wc
    exact Nat.not_le_of_lt small.1 (delta780_square_gap ha hb co fa even bc ev dc)
  exact ⟨hu,diff_cap g h f j k rfl eu ev even hu⟩

#print axioms odd_square_caps780
end Erdos939
