import C62Odds
import C62Z9
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row7_16_0 : run z9 ((O7_16.drop 0).take 32) = true := by decide +kernel
theorem row7_16_32 : run z9 ((O7_16.drop 32).take 32) = true := by decide +kernel
theorem row7_16_64 : run z9 ((O7_16.drop 64).take 32) = true := by decide +kernel
theorem row7_16_96 : run z9 ((O7_16.drop 96).take 32) = true := by decide +kernel
theorem row7_16_128 : run z9 ((O7_16.drop 128).take 32) = true := by decide +kernel
theorem row7_16_160 : run z9 ((O7_16.drop 160).take 32) = true := by decide +kernel
theorem row7_16_192 : run z9 ((O7_16.drop 192).take 32) = true := by decide +kernel
theorem row7_16_224 : run z9 (O7_16.drop 224) = true := by decide +kernel
theorem cert7_16 : run z9 O7_16 = true := firstRows (joined row7_16_0 (joined row7_16_32 (joined row7_16_64 (joined row7_16_96 (joined row7_16_128 (joined row7_16_160 (joined row7_16_192 row7_16_224)))))))
#print axioms cert7_16
theorem row7_17_0 : run z9 ((O7_17.drop 0).take 32) = true := by decide +kernel
theorem row7_17_32 : run z9 ((O7_17.drop 32).take 32) = true := by decide +kernel
theorem row7_17_64 : run z9 ((O7_17.drop 64).take 32) = true := by decide +kernel
theorem row7_17_96 : run z9 ((O7_17.drop 96).take 32) = true := by decide +kernel
theorem row7_17_128 : run z9 ((O7_17.drop 128).take 32) = true := by decide +kernel
theorem row7_17_160 : run z9 ((O7_17.drop 160).take 32) = true := by decide +kernel
theorem row7_17_192 : run z9 ((O7_17.drop 192).take 32) = true := by decide +kernel
theorem row7_17_224 : run z9 (O7_17.drop 224) = true := by decide +kernel
theorem cert7_17 : run z9 O7_17 = true := firstRows (joined row7_17_0 (joined row7_17_32 (joined row7_17_64 (joined row7_17_96 (joined row7_17_128 (joined row7_17_160 (joined row7_17_192 row7_17_224)))))))
#print axioms cert7_17
theorem row7_18_0 : run z9 ((O7_18.drop 0).take 32) = true := by decide +kernel
theorem row7_18_32 : run z9 ((O7_18.drop 32).take 32) = true := by decide +kernel
theorem row7_18_64 : run z9 ((O7_18.drop 64).take 32) = true := by decide +kernel
theorem row7_18_96 : run z9 ((O7_18.drop 96).take 32) = true := by decide +kernel
theorem row7_18_128 : run z9 ((O7_18.drop 128).take 32) = true := by decide +kernel
theorem row7_18_160 : run z9 ((O7_18.drop 160).take 32) = true := by decide +kernel
theorem row7_18_192 : run z9 ((O7_18.drop 192).take 32) = true := by decide +kernel
theorem row7_18_224 : run z9 (O7_18.drop 224) = true := by decide +kernel
theorem cert7_18 : run z9 O7_18 = true := firstRows (joined row7_18_0 (joined row7_18_32 (joined row7_18_64 (joined row7_18_96 (joined row7_18_128 (joined row7_18_160 (joined row7_18_192 row7_18_224)))))))
#print axioms cert7_18
theorem row7_19_0 : run z9 ((O7_19.drop 0).take 32) = true := by decide +kernel
theorem row7_19_32 : run z9 ((O7_19.drop 32).take 32) = true := by decide +kernel
theorem row7_19_64 : run z9 ((O7_19.drop 64).take 32) = true := by decide +kernel
theorem row7_19_96 : run z9 ((O7_19.drop 96).take 32) = true := by decide +kernel
theorem row7_19_128 : run z9 ((O7_19.drop 128).take 32) = true := by decide +kernel
theorem row7_19_160 : run z9 ((O7_19.drop 160).take 32) = true := by decide +kernel
theorem row7_19_192 : run z9 ((O7_19.drop 192).take 32) = true := by decide +kernel
theorem row7_19_224 : run z9 (O7_19.drop 224) = true := by decide +kernel
theorem cert7_19 : run z9 O7_19 = true := firstRows (joined row7_19_0 (joined row7_19_32 (joined row7_19_64 (joined row7_19_96 (joined row7_19_128 (joined row7_19_160 (joined row7_19_192 row7_19_224)))))))
#print axioms cert7_19

end Erdos939.C62
