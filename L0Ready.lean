import L0Glue
import L0Audit5
import L0Audit7
import L0Audit11
import L0Audit13
import L0Audit17
import L0Audit19
import L0Audit23
import L0Audit29
import L0Audit31
import L0Audit37
import L0Audit41
import L0Audit43
namespace Erdos939.Large0
set_option maxRecDepth 600000
set_option maxHeartbeats 1000000000

/-- The common table covers positive fourth-full multiples of 16 strictly below 2^73. -/
theorem goodE_ok {e : Nat} (h : 0 < e) (f : Nat.Full 4 e) (ev : 16 ∣ e)
    (b : e < 2^73) : goodE (e/16) = true :=
  combine safe5 safe7 safe11 safe13 safe17 safe19 safe23 safe29 safe31 safe37 safe41 safe43 h f ev b

#print axioms goodE_ok
end Erdos939.Large0
