import Bridges
import L0Ready
import BDCertified
import B1T0U2XDone
import B1T0U2YDone

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

theorem B1T0U2Clear (s : Nat) : Pending s (1,0,2) :=
  revClear (tree:=R.tree) (ms:=BD.ms) (m:=65184040826194134018) goodE_ok
    BD.certified (by decide +kernel) B1T0U2X.done B1T0U2Y.done

#print axioms B1T0U2Clear
end Erdos939.Folded
