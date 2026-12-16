import Bridges
import L0Ready
import ADCertified
import A9T1U2XDone
import A9T1U2YDone

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

theorem A9T1U2Clear (s : Nat) : Pending s (9,1,2) :=
  revClear (tree:=R.tree) (ms:=AD.ms) (m:=11151673979610698202) goodE_ok
    AD.certified (by decide +kernel) A9T1U2X.done A9T1U2Y.done

#print axioms A9T1U2Clear
end Erdos939.Folded
