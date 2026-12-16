import L0Link
import L0Bits
import L0Audit
namespace Erdos939.Large0
set_option maxRecDepth 600000
set_option maxHeartbeats 1000000000
theorem combine
    (valid5 : Safe e5 1853795 domain)
    (valid7 : Safe e7 2595313 domain)
    (valid11 : Safe e11 4078349 domain)
    (valid13 : Safe e13 4819867 domain)
    (valid17 : Safe e17 6302903 domain)
    (valid19 : Safe e19 7044421 domain)
    (valid23 : Safe e23 8527457 domain)
    (valid29 : Safe e29 10752011 domain)
    (valid31 : Safe e31 11493529 domain)
    (valid37 : Safe e37 13718083 domain)
    (valid41 : Safe e41 15201119 domain)
    (valid43 : Safe e43 15942637 domain)
    {e : Nat} (h : 0 < e) (f : Nat.Full 4 e) (ev : 16 ∣ e)
    (b : e < 2^73) : goodE (e/16) = true := by
  obtain ⟨q,hq,a,ha,hi,eq⟩ := in_domain h f ev b
  rw [goodE,eq]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨valid5 q hq a ha hi,valid7 q hq a ha hi⟩,valid11 q hq a ha hi⟩,valid13 q hq a ha hi⟩,valid17 q hq a ha hi⟩,valid19 q hq a ha hi⟩,valid23 q hq a ha hi⟩,valid29 q hq a ha hi⟩,valid31 q hq a ha hi⟩,valid37 q hq a ha hi⟩,valid41 q hq a ha hi⟩,valid43 q hq a ha hi⟩
#print axioms combine
end Erdos939.Large0
