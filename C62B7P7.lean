import C62Odds
import C62Z9
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row7_28_0 : run z9 ((O7_28.drop 0).take 32) = true := by decide +kernel
theorem row7_28_32 : run z9 ((O7_28.drop 32).take 32) = true := by decide +kernel
theorem row7_28_64 : run z9 ((O7_28.drop 64).take 32) = true := by decide +kernel
theorem row7_28_96 : run z9 ((O7_28.drop 96).take 32) = true := by decide +kernel
theorem row7_28_128 : run z9 ((O7_28.drop 128).take 32) = true := by decide +kernel
theorem row7_28_160 : run z9 ((O7_28.drop 160).take 32) = true := by decide +kernel
theorem row7_28_192 : run z9 ((O7_28.drop 192).take 32) = true := by decide +kernel
theorem row7_28_224 : run z9 (O7_28.drop 224) = true := by decide +kernel
theorem cert7_28 : run z9 O7_28 = true := firstRows (joined row7_28_0 (joined row7_28_32 (joined row7_28_64 (joined row7_28_96 (joined row7_28_128 (joined row7_28_160 (joined row7_28_192 row7_28_224)))))))
#print axioms cert7_28
theorem row7_29_0 : run z9 ((O7_29.drop 0).take 32) = true := by decide +kernel
theorem row7_29_32 : run z9 ((O7_29.drop 32).take 32) = true := by decide +kernel
theorem row7_29_64 : run z9 (O7_29.drop 64) = true := by decide +kernel
theorem cert7_29 : run z9 O7_29 = true := firstRows (joined row7_29_0 (joined row7_29_32 row7_29_64))
#print axioms cert7_29

end Erdos939.C62
