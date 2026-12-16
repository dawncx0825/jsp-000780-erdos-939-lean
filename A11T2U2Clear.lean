import Bridges
import L0Ready
import ADCertified
import A11T2U2XDone
import A11T2U2YDone

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

theorem A11T2U2Clear (s : Nat) : Pending s (11,2,2) :=
  revClear (tree:=R.tree) (ms:=AD.ms) (m:=156023088808593753132) goodE_ok
    AD.certified (by decide +kernel) A11T2U2X.done A11T2U2Y.done

#print axioms A11T2U2Clear
end Erdos939.Folded
