import C62Odds
import C62Z9
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row7_20_0 : run z9 ((O7_20.drop 0).take 32) = true := by decide +kernel
theorem row7_20_32 : run z9 ((O7_20.drop 32).take 32) = true := by decide +kernel
theorem row7_20_64 : run z9 ((O7_20.drop 64).take 32) = true := by decide +kernel
theorem row7_20_96 : run z9 ((O7_20.drop 96).take 32) = true := by decide +kernel
theorem row7_20_128 : run z9 ((O7_20.drop 128).take 32) = true := by decide +kernel
theorem row7_20_160 : run z9 ((O7_20.drop 160).take 32) = true := by decide +kernel
theorem row7_20_192 : run z9 ((O7_20.drop 192).take 32) = true := by decide +kernel
theorem row7_20_224 : run z9 (O7_20.drop 224) = true := by decide +kernel
theorem cert7_20 : run z9 O7_20 = true := firstRows (joined row7_20_0 (joined row7_20_32 (joined row7_20_64 (joined row7_20_96 (joined row7_20_128 (joined row7_20_160 (joined row7_20_192 row7_20_224)))))))
#print axioms cert7_20
theorem row7_21_0 : run z9 ((O7_21.drop 0).take 32) = true := by decide +kernel
theorem row7_21_32 : run z9 ((O7_21.drop 32).take 32) = true := by decide +kernel
theorem row7_21_64 : run z9 ((O7_21.drop 64).take 32) = true := by decide +kernel
theorem row7_21_96 : run z9 ((O7_21.drop 96).take 32) = true := by decide +kernel
theorem row7_21_128 : run z9 ((O7_21.drop 128).take 32) = true := by decide +kernel
theorem row7_21_160 : run z9 ((O7_21.drop 160).take 32) = true := by decide +kernel
theorem row7_21_192 : run z9 ((O7_21.drop 192).take 32) = true := by decide +kernel
theorem row7_21_224 : run z9 (O7_21.drop 224) = true := by decide +kernel
theorem cert7_21 : run z9 O7_21 = true := firstRows (joined row7_21_0 (joined row7_21_32 (joined row7_21_64 (joined row7_21_96 (joined row7_21_128 (joined row7_21_160 (joined row7_21_192 row7_21_224)))))))
#print axioms cert7_21
theorem row7_22_0 : run z9 ((O7_22.drop 0).take 32) = true := by decide +kernel
theorem row7_22_32 : run z9 ((O7_22.drop 32).take 32) = true := by decide +kernel
theorem row7_22_64 : run z9 ((O7_22.drop 64).take 32) = true := by decide +kernel
theorem row7_22_96 : run z9 ((O7_22.drop 96).take 32) = true := by decide +kernel
theorem row7_22_128 : run z9 ((O7_22.drop 128).take 32) = true := by decide +kernel
theorem row7_22_160 : run z9 ((O7_22.drop 160).take 32) = true := by decide +kernel
theorem row7_22_192 : run z9 ((O7_22.drop 192).take 32) = true := by decide +kernel
theorem row7_22_224 : run z9 (O7_22.drop 224) = true := by decide +kernel
theorem cert7_22 : run z9 O7_22 = true := firstRows (joined row7_22_0 (joined row7_22_32 (joined row7_22_64 (joined row7_22_96 (joined row7_22_128 (joined row7_22_160 (joined row7_22_192 row7_22_224)))))))
#print axioms cert7_22
theorem row7_23_0 : run z9 ((O7_23.drop 0).take 32) = true := by decide +kernel
theorem row7_23_32 : run z9 ((O7_23.drop 32).take 32) = true := by decide +kernel
theorem row7_23_64 : run z9 ((O7_23.drop 64).take 32) = true := by decide +kernel
theorem row7_23_96 : run z9 ((O7_23.drop 96).take 32) = true := by decide +kernel
theorem row7_23_128 : run z9 ((O7_23.drop 128).take 32) = true := by decide +kernel
theorem row7_23_160 : run z9 ((O7_23.drop 160).take 32) = true := by decide +kernel
theorem row7_23_192 : run z9 ((O7_23.drop 192).take 32) = true := by decide +kernel
theorem row7_23_224 : run z9 (O7_23.drop 224) = true := by decide +kernel
theorem cert7_23 : run z9 O7_23 = true := firstRows (joined row7_23_0 (joined row7_23_32 (joined row7_23_64 (joined row7_23_96 (joined row7_23_128 (joined row7_23_160 (joined row7_23_192 row7_23_224)))))))
#print axioms cert7_23

end Erdos939.C62
