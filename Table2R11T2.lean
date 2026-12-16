import Plan2R11T2
import Data2R11T2
namespace Erdos939.Cover
open Stream74
set_option maxRecDepth 300000
set_option maxHeartbeats 1000000000
theorem Table2R11T2p0 : Stream74.run (some (161051,969328279178059,969328279177547,1025)) Row2R11T2p0 (none,Plan2R11T2c0) = true := by decide +kernel
theorem Table2R11T2p1 : Stream74.run (some (161051,969328279178059,969328279177035,2049)) Row2R11T2p1 ((some (161051,969328279178059,969328279177547,1025)),[]) = true := by decide +kernel
theorem Table2R11T2p2 : Stream74.run (some (161051,969328279178059,969328279176523,3073)) Row2R11T2p2 ((some (161051,969328279178059,969328279177035,2049)),[]) = true := by decide +kernel
theorem Table2R11T2p3 : Stream74.run (some (161051,969328279178059,969328279176011,4097)) Row2R11T2p3 ((some (161051,969328279178059,969328279176523,3073)),[]) = true := by decide +kernel
theorem Table2R11T2p4 : Stream74.run (some (161051,969328279178059,969328279175499,5121)) Row2R11T2p4 ((some (161051,969328279178059,969328279176011,4097)),[]) = true := by decide +kernel
theorem Table2R11T2p5 : Stream74.run (some (714924299,7590241561,7590241536,51)) Row2R11T2p5 ((some (161051,969328279178059,969328279175499,5121)),Plan2R11T2c5) = true := by decide +kernel
theorem Table2R11T2p6 : Stream74.run none Row2R11T2p6 ((some (714924299,7590241561,7590241536,51)),Plan2R11T2c6) = true := by decide +kernel
theorem Table2R11T2p7 : Stream74.run (some (3796875,884445044071,884445043731,681)) Row2R11T2p7 (none,Plan2R11T2c7) = true := by decide +kernel
theorem Table2R11T2p8 : Stream74.run (some (2187,11847954229775635,11847954229775483,305)) Row2R11T2p8 ((some (3796875,884445044071,884445043731,681)),Plan2R11T2c8) = true := by decide +kernel
theorem Table2R11T2p9 : Stream74.run (some (2187,11847954229775635,11847954229774971,1329)) Row2R11T2p9 ((some (2187,11847954229775635,11847954229775483,305)),[]) = true := by decide +kernel
theorem Table2R11T2p10 : Stream74.run (some (2187,11847954229775635,11847954229774459,2353)) Row2R11T2p10 ((some (2187,11847954229775635,11847954229774971,1329)),[]) = true := by decide +kernel
theorem Table2R11T2p11 : Stream74.run (some (2187,11847954229775635,11847954229773947,3377)) Row2R11T2p11 ((some (2187,11847954229775635,11847954229774459,2353)),[]) = true := by decide +kernel
theorem Table2R11T2p12 : Stream74.run (some (2187,11847954229775635,11847954229773435,4401)) Row2R11T2p12 ((some (2187,11847954229775635,11847954229773947,3377)),[]) = true := by decide +kernel
theorem Table2R11T2p13 : Stream74.run (some (2187,11847954229775635,11847954229772923,5425)) Row2R11T2p13 ((some (2187,11847954229775635,11847954229773435,4401)),[]) = true := by decide +kernel
theorem Table2R11T2p14 : Stream74.run (some (2187,11847954229775635,11847954229772411,6449)) Row2R11T2p14 ((some (2187,11847954229775635,11847954229772923,5425)),[]) = true := by decide +kernel
theorem Table2R11T2p15 : Stream74.run (some (2187,11847954229775635,11847954229771899,7473)) Row2R11T2p15 ((some (2187,11847954229775635,11847954229772411,6449)),[]) = true := by decide +kernel
theorem Table2R11T2p16 : Stream74.run (some (2187,11847954229775635,11847954229771387,8497)) Row2R11T2p16 ((some (2187,11847954229775635,11847954229771899,7473)),[]) = true := by decide +kernel
theorem Table2R11T2p17 : Stream74.run (some (2187,11847954229775635,11847954229770875,9521)) Row2R11T2p17 ((some (2187,11847954229775635,11847954229771387,8497)),[]) = true := by decide +kernel
theorem Table2R11T2p18 : Stream74.run (some (257298363,41943335,41943327,17)) Row2R11T2p18 ((some (2187,11847954229775635,11847954229770875,9521)),Plan2R11T2c18) = true := by decide +kernel
theorem Table2R11T2p19 : Stream74.run none Row2R11T2p19 ((some (257298363,41943335,41943327,17)),Plan2R11T2c19) = true := by decide +kernel
theorem checkedRow2R11T2 : values 2 11 2 = Row2R11T2 := by
  exact assemble certifiedPlan2R11T2 (
    Chain.link Table2R11T2p0 (
    Chain.link Table2R11T2p1 (
    Chain.link Table2R11T2p2 (
    Chain.link Table2R11T2p3 (
    Chain.link Table2R11T2p4 (
    Chain.link Table2R11T2p5 (
    Chain.link Table2R11T2p6 (
    Chain.link Table2R11T2p7 (
    Chain.link Table2R11T2p8 (
    Chain.link Table2R11T2p9 (
    Chain.link Table2R11T2p10 (
    Chain.link Table2R11T2p11 (
    Chain.link Table2R11T2p12 (
    Chain.link Table2R11T2p13 (
    Chain.link Table2R11T2p14 (
    Chain.link Table2R11T2p15 (
    Chain.link Table2R11T2p16 (
    Chain.link Table2R11T2p17 (
    Chain.link Table2R11T2p18 (
    Chain.link Table2R11T2p19 (
      Chain.stop)))))))))))))))))))))
#print axioms checkedRow2R11T2
end Erdos939.Cover
