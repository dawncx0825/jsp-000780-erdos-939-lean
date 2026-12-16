import Bridges
import L0Ready
import ADCertified
import A13T2U2XDone
import A13T2U2YDone

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

theorem A13T2U2Clear (s : Nat) : Pending s (13,2,2) :=
  revClear (tree:=R.tree) (ms:=AD.ms) (m:=111731797220485658126) goodE_ok
    AD.certified (by decide +kernel) A13T2U2X.done A13T2U2Y.done

#print axioms A13T2U2Clear
end Erdos939.Folded
