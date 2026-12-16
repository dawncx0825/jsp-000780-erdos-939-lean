import Bridges
import L0Ready
import BDCertified
import B5T2U2XDone
import B5T2U2YDone

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

theorem B5T2U2Clear (s : Nat) : Pending s (5,2,2) :=
  revClear (tree:=R.tree) (ms:=BD.ms) (m:=755349332346378253126) goodE_ok
    BD.certified (by decide +kernel) B5T2U2X.done B5T2U2Y.done

#print axioms B5T2U2Clear
end Erdos939.Folded
