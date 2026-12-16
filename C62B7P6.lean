import C62Odds
import C62Z9
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row7_24_0 : run z9 ((O7_24.drop 0).take 32) = true := by decide +kernel
theorem row7_24_32 : run z9 ((O7_24.drop 32).take 32) = true := by decide +kernel
theorem row7_24_64 : run z9 ((O7_24.drop 64).take 32) = true := by decide +kernel
theorem row7_24_96 : run z9 ((O7_24.drop 96).take 32) = true := by decide +kernel
theorem row7_24_128 : run z9 ((O7_24.drop 128).take 32) = true := by decide +kernel
theorem row7_24_160 : run z9 ((O7_24.drop 160).take 32) = true := by decide +kernel
theorem row7_24_192 : run z9 ((O7_24.drop 192).take 32) = true := by decide +kernel
theorem row7_24_224 : run z9 (O7_24.drop 224) = true := by decide +kernel
theorem cert7_24 : run z9 O7_24 = true := firstRows (joined row7_24_0 (joined row7_24_32 (joined row7_24_64 (joined row7_24_96 (joined row7_24_128 (joined row7_24_160 (joined row7_24_192 row7_24_224)))))))
#print axioms cert7_24
theorem row7_25_0 : run z9 ((O7_25.drop 0).take 32) = true := by decide +kernel
theorem row7_25_32 : run z9 ((O7_25.drop 32).take 32) = true := by decide +kernel
theorem row7_25_64 : run z9 ((O7_25.drop 64).take 32) = true := by decide +kernel
theorem row7_25_96 : run z9 ((O7_25.drop 96).take 32) = true := by decide +kernel
theorem row7_25_128 : run z9 ((O7_25.drop 128).take 32) = true := by decide +kernel
theorem row7_25_160 : run z9 ((O7_25.drop 160).take 32) = true := by decide +kernel
theorem row7_25_192 : run z9 ((O7_25.drop 192).take 32) = true := by decide +kernel
theorem row7_25_224 : run z9 (O7_25.drop 224) = true := by decide +kernel
theorem cert7_25 : run z9 O7_25 = true := firstRows (joined row7_25_0 (joined row7_25_32 (joined row7_25_64 (joined row7_25_96 (joined row7_25_128 (joined row7_25_160 (joined row7_25_192 row7_25_224)))))))
#print axioms cert7_25
theorem row7_26_0 : run z9 ((O7_26.drop 0).take 32) = true := by decide +kernel
theorem row7_26_32 : run z9 ((O7_26.drop 32).take 32) = true := by decide +kernel
theorem row7_26_64 : run z9 ((O7_26.drop 64).take 32) = true := by decide +kernel
theorem row7_26_96 : run z9 ((O7_26.drop 96).take 32) = true := by decide +kernel
theorem row7_26_128 : run z9 ((O7_26.drop 128).take 32) = true := by decide +kernel
theorem row7_26_160 : run z9 ((O7_26.drop 160).take 32) = true := by decide +kernel
theorem row7_26_192 : run z9 ((O7_26.drop 192).take 32) = true := by decide +kernel
theorem row7_26_224 : run z9 (O7_26.drop 224) = true := by decide +kernel
theorem cert7_26 : run z9 O7_26 = true := firstRows (joined row7_26_0 (joined row7_26_32 (joined row7_26_64 (joined row7_26_96 (joined row7_26_128 (joined row7_26_160 (joined row7_26_192 row7_26_224)))))))
#print axioms cert7_26
theorem row7_27_0 : run z9 ((O7_27.drop 0).take 32) = true := by decide +kernel
theorem row7_27_32 : run z9 ((O7_27.drop 32).take 32) = true := by decide +kernel
theorem row7_27_64 : run z9 ((O7_27.drop 64).take 32) = true := by decide +kernel
theorem row7_27_96 : run z9 ((O7_27.drop 96).take 32) = true := by decide +kernel
theorem row7_27_128 : run z9 ((O7_27.drop 128).take 32) = true := by decide +kernel
theorem row7_27_160 : run z9 ((O7_27.drop 160).take 32) = true := by decide +kernel
theorem row7_27_192 : run z9 ((O7_27.drop 192).take 32) = true := by decide +kernel
theorem row7_27_224 : run z9 (O7_27.drop 224) = true := by decide +kernel
theorem cert7_27 : run z9 O7_27 = true := firstRows (joined row7_27_0 (joined row7_27_32 (joined row7_27_64 (joined row7_27_96 (joined row7_27_128 (joined row7_27_160 (joined row7_27_192 row7_27_224)))))))
#print axioms cert7_27

end Erdos939.C62
