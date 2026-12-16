import Bridges
import L0Ready
import ADCertified
import A7T2U2XDone
import A7T2U2YDone

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

theorem A7T2U2Clear (s : Nat) : Pending s (7,2,2) :=
  revClear (tree:=R.tree) (ms:=AD.ms) (m:=385315670875108054376) goodE_ok
    AD.certified (by decide +kernel) A7T2U2X.done A7T2U2Y.done

#print axioms A7T2U2Clear
end Erdos939.Folded
