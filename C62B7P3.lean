import C62Odds
import C62Z9
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row7_12_0 : run z9 ((O7_12.drop 0).take 32) = true := by decide +kernel
theorem row7_12_32 : run z9 ((O7_12.drop 32).take 32) = true := by decide +kernel
theorem row7_12_64 : run z9 ((O7_12.drop 64).take 32) = true := by decide +kernel
theorem row7_12_96 : run z9 ((O7_12.drop 96).take 32) = true := by decide +kernel
theorem row7_12_128 : run z9 ((O7_12.drop 128).take 32) = true := by decide +kernel
theorem row7_12_160 : run z9 ((O7_12.drop 160).take 32) = true := by decide +kernel
theorem row7_12_192 : run z9 ((O7_12.drop 192).take 32) = true := by decide +kernel
theorem row7_12_224 : run z9 (O7_12.drop 224) = true := by decide +kernel
theorem cert7_12 : run z9 O7_12 = true := firstRows (joined row7_12_0 (joined row7_12_32 (joined row7_12_64 (joined row7_12_96 (joined row7_12_128 (joined row7_12_160 (joined row7_12_192 row7_12_224)))))))
#print axioms cert7_12
theorem row7_13_0 : run z9 ((O7_13.drop 0).take 32) = true := by decide +kernel
theorem row7_13_32 : run z9 ((O7_13.drop 32).take 32) = true := by decide +kernel
theorem row7_13_64 : run z9 ((O7_13.drop 64).take 32) = true := by decide +kernel
theorem row7_13_96 : run z9 ((O7_13.drop 96).take 32) = true := by decide +kernel
theorem row7_13_128 : run z9 ((O7_13.drop 128).take 32) = true := by decide +kernel
theorem row7_13_160 : run z9 ((O7_13.drop 160).take 32) = true := by decide +kernel
theorem row7_13_192 : run z9 ((O7_13.drop 192).take 32) = true := by decide +kernel
theorem row7_13_224 : run z9 (O7_13.drop 224) = true := by decide +kernel
theorem cert7_13 : run z9 O7_13 = true := firstRows (joined row7_13_0 (joined row7_13_32 (joined row7_13_64 (joined row7_13_96 (joined row7_13_128 (joined row7_13_160 (joined row7_13_192 row7_13_224)))))))
#print axioms cert7_13
theorem row7_14_0 : run z9 ((O7_14.drop 0).take 32) = true := by decide +kernel
theorem row7_14_32 : run z9 ((O7_14.drop 32).take 32) = true := by decide +kernel
theorem row7_14_64 : run z9 ((O7_14.drop 64).take 32) = true := by decide +kernel
theorem row7_14_96 : run z9 ((O7_14.drop 96).take 32) = true := by decide +kernel
theorem row7_14_128 : run z9 ((O7_14.drop 128).take 32) = true := by decide +kernel
theorem row7_14_160 : run z9 ((O7_14.drop 160).take 32) = true := by decide +kernel
theorem row7_14_192 : run z9 ((O7_14.drop 192).take 32) = true := by decide +kernel
theorem row7_14_224 : run z9 (O7_14.drop 224) = true := by decide +kernel
theorem cert7_14 : run z9 O7_14 = true := firstRows (joined row7_14_0 (joined row7_14_32 (joined row7_14_64 (joined row7_14_96 (joined row7_14_128 (joined row7_14_160 (joined row7_14_192 row7_14_224)))))))
#print axioms cert7_14
theorem row7_15_0 : run z9 ((O7_15.drop 0).take 32) = true := by decide +kernel
theorem row7_15_32 : run z9 ((O7_15.drop 32).take 32) = true := by decide +kernel
theorem row7_15_64 : run z9 ((O7_15.drop 64).take 32) = true := by decide +kernel
theorem row7_15_96 : run z9 ((O7_15.drop 96).take 32) = true := by decide +kernel
theorem row7_15_128 : run z9 ((O7_15.drop 128).take 32) = true := by decide +kernel
theorem row7_15_160 : run z9 ((O7_15.drop 160).take 32) = true := by decide +kernel
theorem row7_15_192 : run z9 ((O7_15.drop 192).take 32) = true := by decide +kernel
theorem row7_15_224 : run z9 (O7_15.drop 224) = true := by decide +kernel
theorem cert7_15 : run z9 O7_15 = true := firstRows (joined row7_15_0 (joined row7_15_32 (joined row7_15_64 (joined row7_15_96 (joined row7_15_128 (joined row7_15_160 (joined row7_15_192 row7_15_224)))))))
#print axioms cert7_15

end Erdos939.C62
