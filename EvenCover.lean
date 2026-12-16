import EvenGrid
import EvenCore

namespace Erdos939.C62
set_option maxRecDepth 100000
set_option maxHeartbeats 500000000

theorem same_pairs : (weightedCoefficients780 (2^62-1) == pairsC grid62) = true := by
  decide +kernel

theorem even_cover {c : Nat} (cp : 0<c) (fc : Nat.Full 4 c) (e : 16 ∣ c)
    (w : c * delta780 c ^ 2 < 2 ^ cDepth780 c) : validC c = true ∧ extraC c = true :=
  via_grid checked62 (beq_iff_eq.mp same_pairs) cp fc e w

#print axioms same_pairs
#print axioms even_cover
end Erdos939.C62
