import TailSource
import Tail2
import Tail3
import Tail5
import Tail7
import Global74
import Heavy74

namespace Erdos939
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Large1

set_option maxHeartbeats 1200000

private theorem large_tail_shape {x e : Nat}
    (hx : 0<x) (lt : x<e) (co : x.Coprime e)
    (fx : Nat.Full 4 x) (fe : Nat.Full 4 e) (fy : Nat.Full 4 (x+e))
    (ev : 16 ∣ e) (big : 2^73≤e) (pure : ∃ t : Nat, x+e=t^4) :
    2^72<x ∧ x+e<2^74 ∧
      (delta780 e=2 ∨ delta780 e=3 ∨ delta780 e=5 ∨ delta780 e=7) := by
  have he := hx.trans lt
  have pos := delta780_pos he
  have hbase : e ≤ e*delta780 e^2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have ev2 : 2 ∣ e := by omega
  have hratio : x>2^72 := by
    by_contra! small
    have d := even_band780 global74 hx lt co fx fe fy ev2 band2 (by omega)
    have cap : bBand780 84 e ≤ 72 := by unfold bBand780 saving780;split_ifs <;> decide
    have b := hbase.trans_lt (d.trans_le (Nat.pow_le_pow_right (by decide) cap))
    omega
  have bound : x+e<2^74 := (Nat.le_mul_of_pos_right _
    (by have := delta780_pos (by omega : 0<x+e);positivity : 0<delta780 (x+e)^2)).trans_lt
      (weighted_bound global74 hx lt co fx fe fy).1
  have ne : delta780 e ≠ 1 := by
    intro h
    have pe : e = (Nat.floorRoot 4 e)^4 := by
      simpa only [h,one_mul] using delta780_spec e
    obtain ⟨t,ht⟩ := pure
    exact noTwoFourth780 hx he co fx bound pe ht
  have wt := even_b780 global74 hx lt co fx fe fy ev2
  have u : delta780 e < 8 := by
    by_contra! ge
    have cap : bDepth780 e ≤ 79 := by unfold bDepth780;split_ifs <;> decide
    have bad := (Nat.mul_le_mul big (Nat.pow_le_pow_left ge 2)).trans_lt
      (wt.trans_le (Nat.pow_le_pow_right (by decide) cap))
    exact (by decide : ¬ (2:Nat)^73*8^2<2^79) bad
  have v : 2 ∣ delta780 e → delta780 e < 3 := by
    intro d
    have h := Nat.prime_two.factorization_pos_of_dvd pos.ne' d
    rw [delta780_factorization] at h
    have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization he.ne').mp
      (show 2^4 ∣ e from ev)
    have h32 : 32 ∣ e := (Nat.prime_two.pow_dvd_iff_le_factorization he.ne').mpr
      (by omega : 5 ≤ e.factorization 2)
    have cap : bDepth780 e ≤ 76 := by
      unfold bDepth780
      split_ifs <;> decide
    by_contra! ge
    have bad := (Nat.mul_le_mul big (Nat.pow_le_pow_left ge 2)).trans_lt
      (wt.trans_le (Nat.pow_le_pow_right (by decide) cap))
    exact (by decide : ¬ (2:Nat)^73*3^2<2^76) bad
  exact ⟨hratio,bound,by omega⟩

/-- With the smaller odd input in type 2 and the sum a fourth power,
    an even summand at least 2^73 is impossible. -/
theorem largeTail {x y : Nat} (hx : x ∈ Cover.values 0 1 2)
    (hy : y ∈ Cover.values 2 1 0) (hit : Strip.Hit 1 x y)
    (big : 2^73 ≤ y-x) : False := by
  have fx := (Cover.values_full hx).1
  obtain ⟨fy,hy4⟩ := Cover.values_full hy
  obtain ⟨t,ht⟩ := hy4 rfl
  obtain ⟨d,_,fe,hp,_,eq,co,_,large⟩ := hit
  rw [eq] at big co ht fy
  rw [Nat.add_sub_cancel_left] at big
  have lt := large rfl
  obtain ⟨lo,hi,cs⟩ := large_tail_shape hp lt (Nat.coprime_self_add_right.mp co)
    fx fe fy (dvd_mul_right 16 d) big ⟨_,ht⟩
  have odd : t%2=1 := by
    by_contra bad
    have t2 : 2 ∣ t := by omega
    have y2 : 2 ∣ x+16*d := by rw [ht];exact dvd_pow t2 (by decide)
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes co (by omega) y2)
  have hi' : t^4<2^74 := ht ▸ hi
  have low : 3*2^72<t^4 := by omega
  have co' : x.Coprime (t^4) := ht ▸ co
  have mem := in_tail hx lo
  have e := delta780_spec (16*d)
  rw [e] at lt ht
  rcases cs with h|h|h|h
  · rw [h] at lt ht
    exact pass2 _ mem _ _ odd low hi' ht.symm co' lt
  · rw [h] at lt ht
    exact pass3 _ mem _ _ odd low hi' ht.symm co' lt
  · rw [h] at lt ht
    exact pass5 _ mem _ _ odd low hi' ht.symm co' lt
  · rw [h] at lt ht
    exact pass7 _ mem _ _ odd low hi' ht.symm co' lt

#print axioms largeTail
end Erdos939
