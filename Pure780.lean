import PureCert780
import Delta780

namespace Erdos939

/-- No primitive difference of two positive fourth powers below 2^74
is fourth-full. Here b is allowed to be either summand. -/
theorem noTwoFourth780 {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (co : a.Coprime b) (fa : Nat.Full 4 a) (bound : a+b < 2^74)
    (eb : b = y^4) (ec : a+b = x^4) : False := by
  subst b
  have hxy : y < x := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (by omega)
  have hy : 0 < y := by by_contra! h; rw [show y=0 by omega] at hb; contradiction
  have hp : (x^4).Coprime (y^4) := by
    rw [← ec]
    exact (Nat.coprime_add_self_right.mpr co.symm).symm
  have hco : x.Coprime y := Nat.Coprime.of_dvd_left (dvd_pow_self x (by decide : 4 ≠ 0))
    (Nat.Coprime.of_dvd_right (dvd_pow_self y (by decide : 4 ≠ 0)) hp)
  exact Pure.excluded Pure.ok hxy hy ha ec hco fa (by omega)

/-- If c is a fourth power, neither summand can be one. -/
theorem notBothDeltaOne780 {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (co : a.Coprime b) (fa : Nat.Full 4 a) (bound : a+b < 2^74)
    (eb : delta780 b = 1) (ec : delta780 (a+b) = 1) : False := by
  apply noTwoFourth780 (y := Nat.floorRoot 4 b) (x := Nat.floorRoot 4 (a+b))
    ha hb co fa bound
  · simpa only [eb,one_mul] using delta780_spec b
  · simpa only [ec,one_mul] using delta780_spec (a+b)

#print axioms noTwoFourth780
#print axioms notBothDeltaOne780
end Erdos939
