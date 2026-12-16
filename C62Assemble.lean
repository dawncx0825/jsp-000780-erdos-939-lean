import EvenCover
import C62OddCover
namespace Erdos939.C62
open OAI.NumberTheory.Beal.Cyclic

def PairCheck : Prop :=
  ∀ {a b : Nat}, a ∈ odds (a%16) → b ∈ odds (b%16) →
  a%2 = 1 → b%2 = 1 → a.Coprime b → 16 ∣ a+b →
  validC (a+b) = true ∧ extraC (a+b) = true → False

theorem no_even_sum (g : Global Shape.Local) (pairs : PairCheck)
    {a b : Nat} (ha : 0<a) (hab : a<b) (co : a.Coprime b)
    (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b))
    (ev : 2 ∣ a+b) : False := by
  have hw := even_c780 g ha hab co fa fb fc ev
  have cp : 0 < a+b := by omega
  have e : 16 ∣ a+b := fc 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ev,cp.ne'⟩)
  have cover := even_cover cp fc e hw
  have A := delta780_pos cp
  have lim := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right (a+b)
    (by positivity : 0 < delta780 (a+b)^2)) hw
  have dep : cDepth780 (a+b) ≤ 62 := by unfold cDepth780; split_ifs <;> decide
  have lt := lim.trans_le (Nat.pow_le_pow_right (by decide) dep)
  have odd : a%2 = 1 ∧ b%2 = 1 := by
    have ne : ¬(2 ∣ a ∧ 2 ∣ b) :=
      fun h => Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes co h.1 h.2)
    omega
  exact pairs (odds_cover odd.1 (by omega) fa)
    (odds_cover odd.2 (by omega) fb) odd.1 odd.2 co e cover

#print axioms no_even_sum
end Erdos939.C62
