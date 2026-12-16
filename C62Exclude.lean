import C62Join
import C62Pair15
import C62Pair13
import C62Pair7
import C62Pair5

namespace Erdos939.C62

theorem exclude {a b : Nat} (ha : a ∈ odds (a%16)) (hb : b ∈ odds (b%16))
    (oa : a%2 = 1) (ob : b%2 = 1) (hc : Nat.Coprime a b)
    (he : 16 ∣ a+b) (h : validC (a+b) = true ∧ extraC (a+b) = true) : False :=
  join_pairs coverX15 coverY1 coverX13 coverY3 coverX7 coverY9 coverX5 coverY11
    ha hb oa ob hc he h

#print axioms exclude
end Erdos939.C62
