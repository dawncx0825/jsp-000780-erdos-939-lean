import Bridges
import LargeTail
import L0Ready
import FDCertified
import FMainDone
import FExtraDone
import FSumDone

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

theorem bothForward (s : Nat) (hs : s ≤ 1) : Pending s (1,2,0) :=
  forwardClear (tree:=F.tree) (ms:=FD.ms) goodE_ok largeTail FD.certified hs
    FSum.done FMain.done FExtra.done

#print axioms bothForward
end Erdos939.Folded
