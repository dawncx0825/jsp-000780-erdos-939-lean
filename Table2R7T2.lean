import Plan2R7T2
import Data2R7T2
namespace Erdos939.Cover
open Stream74
set_option maxRecDepth 300000
set_option maxHeartbeats 1000000000
theorem Table2R7T2p0 : Stream74.run (some (16807,22936830173383273,22936830173382761,1025)) Row2R7T2p0 (none,Plan2R7T2c0) = true := by decide +kernel
theorem Table2R7T2p1 : Stream74.run (some (16807,22936830173383273,22936830173382249,2049)) Row2R7T2p1 ((some (16807,22936830173383273,22936830173382761,1025)),[]) = true := by decide +kernel
theorem Table2R7T2p2 : Stream74.run (some (16807,22936830173383273,22936830173381737,3073)) Row2R7T2p2 ((some (16807,22936830173383273,22936830173382249,2049)),[]) = true := by decide +kernel
theorem Table2R7T2p3 : Stream74.run (some (16807,22936830173383273,22936830173381225,4097)) Row2R7T2p3 ((some (16807,22936830173383273,22936830173381737,3073)),[]) = true := by decide +kernel
theorem Table2R7T2p4 : Stream74.run (some (16807,22936830173383273,22936830173380713,5121)) Row2R7T2p4 ((some (16807,22936830173383273,22936830173381225,4097)),[]) = true := by decide +kernel
theorem Table2R7T2p5 : Stream74.run (some (16807,22936830173383273,22936830173380201,6145)) Row2R7T2p5 ((some (16807,22936830173383273,22936830173380713,5121)),[]) = true := by decide +kernel
theorem Table2R7T2p6 : Stream74.run (some (16807,22936830173383273,22936830173379689,7169)) Row2R7T2p6 ((some (16807,22936830173383273,22936830173380201,6145)),[]) = true := by decide +kernel
theorem Table2R7T2p7 : Stream74.run (some (16807,22936830173383273,22936830173379177,8193)) Row2R7T2p7 ((some (16807,22936830173383273,22936830173379689,7169)),[]) = true := by decide +kernel
theorem Table2R7T2p8 : Stream74.run (some (16807,22936830173383273,22936830173378665,9217)) Row2R7T2p8 ((some (16807,22936830173383273,22936830173379177,8193)),[]) = true := by decide +kernel
theorem Table2R7T2p9 : Stream74.run (some (16807,22936830173383273,22936830173378153,10241)) Row2R7T2p9 ((some (16807,22936830173383273,22936830173378665,9217)),[]) = true := by decide +kernel
theorem Table2R7T2p10 : Stream74.run (some (16807,22936830173383273,22936830173377641,11265)) Row2R7T2p10 ((some (16807,22936830173383273,22936830173378153,10241)),[]) = true := by decide +kernel
theorem Table2R7T2p11 : Stream74.run (some (16807,22936830173383273,22936830173377129,12289)) Row2R7T2p11 ((some (16807,22936830173383273,22936830173377641,11265)),[]) = true := by decide +kernel
theorem Table2R7T2p12 : Stream74.run (some (6436343,5547851490631,5547851490128,1007)) Row2R7T2p12 ((some (16807,22936830173383273,22936830173377129,12289)),Plan2R7T2c12) = true := by decide +kernel
theorem Table2R7T2p13 : Stream74.run (some (90224199,137647215367,137647215119,497)) Row2R7T2p13 ((some (6436343,5547851490631,5547851490128,1007)),Plan2R7T2c13) = true := by decide +kernel
theorem Table2R7T2p14 : Stream74.run (some (78502725751,10553124,10553117,15)) Row2R7T2p14 ((some (90224199,137647215367,137647215119,497)),Plan2R7T2c14) = true := by decide +kernel
theorem Table2R7T2p15 : Stream74.run (some (6834375,151653814141,151653814018,247)) Row2R7T2p15 ((some (78502725751,10553124,10553117,15)),Plan2R7T2c15) = true := by decide +kernel
theorem Table2R7T2p16 : Stream74.run (some (823543,194959839636,194959839493,287)) Row2R7T2p16 ((some (6834375,151653814141,151653814018,247)),Plan2R7T2c16) = true := by decide +kernel
theorem Table2R7T2p17 : Stream74.run none Row2R7T2p17 ((some (823543,194959839636,194959839493,287)),Plan2R7T2c17) = true := by decide +kernel
theorem checkedRow2R7T2 : values 2 7 2 = Row2R7T2 := by
  exact assemble certifiedPlan2R7T2 (
    Chain.link Table2R7T2p0 (
    Chain.link Table2R7T2p1 (
    Chain.link Table2R7T2p2 (
    Chain.link Table2R7T2p3 (
    Chain.link Table2R7T2p4 (
    Chain.link Table2R7T2p5 (
    Chain.link Table2R7T2p6 (
    Chain.link Table2R7T2p7 (
    Chain.link Table2R7T2p8 (
    Chain.link Table2R7T2p9 (
    Chain.link Table2R7T2p10 (
    Chain.link Table2R7T2p11 (
    Chain.link Table2R7T2p12 (
    Chain.link Table2R7T2p13 (
    Chain.link Table2R7T2p14 (
    Chain.link Table2R7T2p15 (
    Chain.link Table2R7T2p16 (
    Chain.link Table2R7T2p17 (
      Chain.stop)))))))))))))))))))
#print axioms checkedRow2R7T2
end Erdos939.Cover
