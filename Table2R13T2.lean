import Plan2R13T2
import Data2R13T2
namespace Erdos939.Cover
open Stream74
set_option maxRecDepth 300000
set_option maxHeartbeats 1000000000
theorem Table2R13T2p0 : Stream74.run (some (371293,301034460009287,301034460008775,1025)) Row2R13T2p0 (none,Plan2R13T2c0) = true := by decide +kernel
theorem Table2R13T2p1 : Stream74.run (some (371293,301034460009287,301034460008263,2049)) Row2R13T2p1 ((some (371293,301034460009287,301034460008775,1025)),[]) = true := by decide +kernel
theorem Table2R13T2p2 : Stream74.run (some (371293,301034460009287,301034460007751,3073)) Row2R13T2p2 ((some (371293,301034460009287,301034460008263,2049)),[]) = true := by decide +kernel
theorem Table2R13T2p3 : Stream74.run (some (371293,301034460009287,301034460007239,4097)) Row2R13T2p3 ((some (371293,301034460009287,301034460007751,3073)),[]) = true := by decide +kernel
theorem Table2R13T2p4 : Stream74.run (some (20511149,1095049355317,1095049354840,955)) Row2R13T2p4 ((some (371293,301034460009287,301034460007239,4097)),Plan2R13T2c4) = true := by decide +kernel
theorem Table2R13T2p5 : Stream74.run (some (1036579476493,284692,284689,7)) Row2R13T2p5 ((some (20511149,1095049355317,1095049354840,955)),Plan2R13T2c5) = true := by decide +kernel
theorem Table2R13T2p6 : Stream74.run (some (2278125,4094652981810,4094652981458,705)) Row2R13T2p6 ((some (1036579476493,284692,284689,7)),Plan2R13T2c6) = true := by decide +kernel
theorem Table2R13T2p7 : Stream74.run none Row2R13T2p7 ((some (2278125,4094652981810,4094652981458,705)),Plan2R13T2c7) = true := by decide +kernel
theorem Table2R13T2p8 : Stream74.run (some (78125,15474250491067,15474250490788,559)) Row2R13T2p8 (none,Plan2R13T2c8) = true := by decide +kernel
theorem Table2R13T2p9 : Stream74.run (some (78125,15474250491067,15474250490276,1583)) Row2R13T2p9 ((some (78125,15474250491067,15474250490788,559)),[]) = true := by decide +kernel
theorem Table2R13T2p10 : Stream74.run none Row2R13T2p10 ((some (78125,15474250491067,15474250490276,1583)),Plan2R13T2c10) = true := by decide +kernel
theorem checkedRow2R13T2 : values 2 13 2 = Row2R13T2 := by
  exact assemble certifiedPlan2R13T2 (
    Chain.link Table2R13T2p0 (
    Chain.link Table2R13T2p1 (
    Chain.link Table2R13T2p2 (
    Chain.link Table2R13T2p3 (
    Chain.link Table2R13T2p4 (
    Chain.link Table2R13T2p5 (
    Chain.link Table2R13T2p6 (
    Chain.link Table2R13T2p7 (
    Chain.link Table2R13T2p8 (
    Chain.link Table2R13T2p9 (
    Chain.link Table2R13T2p10 (
      Chain.stop))))))))))))
#print axioms checkedRow2R13T2
end Erdos939.Cover
