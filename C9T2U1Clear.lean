import Bridges
import L0Ready
import CDCertified
import C9T2U1XDone
import C9T2U1YDone

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

theorem C9T2U1Clear (s : Nat) : Pending s (9,2,1) :=
  revClear (tree:=R.tree) (ms:=CD.ms) (m:=233156743001277076810) goodE_ok
    CD.certified (by decide +kernel) C9T2U1X.done C9T2U1Y.done

#print axioms C9T2U1Clear
end Erdos939.Folded
