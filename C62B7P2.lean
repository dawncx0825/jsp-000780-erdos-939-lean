import C62Odds
import C62Z9
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row7_8_0 : run z9 ((O7_8.drop 0).take 32) = true := by decide +kernel
theorem row7_8_32 : run z9 ((O7_8.drop 32).take 32) = true := by decide +kernel
theorem row7_8_64 : run z9 ((O7_8.drop 64).take 32) = true := by decide +kernel
theorem row7_8_96 : run z9 ((O7_8.drop 96).take 32) = true := by decide +kernel
theorem row7_8_128 : run z9 ((O7_8.drop 128).take 32) = true := by decide +kernel
theorem row7_8_160 : run z9 ((O7_8.drop 160).take 32) = true := by decide +kernel
theorem row7_8_192 : run z9 ((O7_8.drop 192).take 32) = true := by decide +kernel
theorem row7_8_224 : run z9 (O7_8.drop 224) = true := by decide +kernel
theorem cert7_8 : run z9 O7_8 = true := firstRows (joined row7_8_0 (joined row7_8_32 (joined row7_8_64 (joined row7_8_96 (joined row7_8_128 (joined row7_8_160 (joined row7_8_192 row7_8_224)))))))
#print axioms cert7_8
theorem row7_9_0 : run z9 ((O7_9.drop 0).take 32) = true := by decide +kernel
theorem row7_9_32 : run z9 ((O7_9.drop 32).take 32) = true := by decide +kernel
theorem row7_9_64 : run z9 ((O7_9.drop 64).take 32) = true := by decide +kernel
theorem row7_9_96 : run z9 ((O7_9.drop 96).take 32) = true := by decide +kernel
theorem row7_9_128 : run z9 ((O7_9.drop 128).take 32) = true := by decide +kernel
theorem row7_9_160 : run z9 ((O7_9.drop 160).take 32) = true := by decide +kernel
theorem row7_9_192 : run z9 ((O7_9.drop 192).take 32) = true := by decide +kernel
theorem row7_9_224 : run z9 (O7_9.drop 224) = true := by decide +kernel
theorem cert7_9 : run z9 O7_9 = true := firstRows (joined row7_9_0 (joined row7_9_32 (joined row7_9_64 (joined row7_9_96 (joined row7_9_128 (joined row7_9_160 (joined row7_9_192 row7_9_224)))))))
#print axioms cert7_9
theorem row7_10_0 : run z9 ((O7_10.drop 0).take 32) = true := by decide +kernel
theorem row7_10_32 : run z9 ((O7_10.drop 32).take 32) = true := by decide +kernel
theorem row7_10_64 : run z9 ((O7_10.drop 64).take 32) = true := by decide +kernel
theorem row7_10_96 : run z9 ((O7_10.drop 96).take 32) = true := by decide +kernel
theorem row7_10_128 : run z9 ((O7_10.drop 128).take 32) = true := by decide +kernel
theorem row7_10_160 : run z9 ((O7_10.drop 160).take 32) = true := by decide +kernel
theorem row7_10_192 : run z9 ((O7_10.drop 192).take 32) = true := by decide +kernel
theorem row7_10_224 : run z9 (O7_10.drop 224) = true := by decide +kernel
theorem cert7_10 : run z9 O7_10 = true := firstRows (joined row7_10_0 (joined row7_10_32 (joined row7_10_64 (joined row7_10_96 (joined row7_10_128 (joined row7_10_160 (joined row7_10_192 row7_10_224)))))))
#print axioms cert7_10
theorem row7_11_0 : run z9 ((O7_11.drop 0).take 32) = true := by decide +kernel
theorem row7_11_32 : run z9 ((O7_11.drop 32).take 32) = true := by decide +kernel
theorem row7_11_64 : run z9 ((O7_11.drop 64).take 32) = true := by decide +kernel
theorem row7_11_96 : run z9 ((O7_11.drop 96).take 32) = true := by decide +kernel
theorem row7_11_128 : run z9 ((O7_11.drop 128).take 32) = true := by decide +kernel
theorem row7_11_160 : run z9 ((O7_11.drop 160).take 32) = true := by decide +kernel
theorem row7_11_192 : run z9 ((O7_11.drop 192).take 32) = true := by decide +kernel
theorem row7_11_224 : run z9 (O7_11.drop 224) = true := by decide +kernel
theorem cert7_11 : run z9 O7_11 = true := firstRows (joined row7_11_0 (joined row7_11_32 (joined row7_11_64 (joined row7_11_96 (joined row7_11_128 (joined row7_11_160 (joined row7_11_192 row7_11_224)))))))
#print axioms cert7_11

end Erdos939.C62
