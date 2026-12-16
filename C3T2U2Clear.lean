import Bridges
import L0Ready
import CDCertified
import C3T2U2XDone
import C3T2U2YDone

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

theorem C3T2U2Clear (s : Nat) : Pending s (3,2,2) :=
  revClear (tree:=R.tree) (ms:=CD.ms) (m:=2098726990516393352164) goodE_ok
    CD.certified (by decide +kernel) C3T2U2X.done C3T2U2Y.done

#print axioms C3T2U2Clear
end Erdos939.Folded
