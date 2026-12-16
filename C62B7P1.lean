import C62Odds
import C62Z9
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row7_4_0 : run z9 ((O7_4.drop 0).take 32) = true := by decide +kernel
theorem row7_4_32 : run z9 ((O7_4.drop 32).take 32) = true := by decide +kernel
theorem row7_4_64 : run z9 ((O7_4.drop 64).take 32) = true := by decide +kernel
theorem row7_4_96 : run z9 ((O7_4.drop 96).take 32) = true := by decide +kernel
theorem row7_4_128 : run z9 ((O7_4.drop 128).take 32) = true := by decide +kernel
theorem row7_4_160 : run z9 ((O7_4.drop 160).take 32) = true := by decide +kernel
theorem row7_4_192 : run z9 ((O7_4.drop 192).take 32) = true := by decide +kernel
theorem row7_4_224 : run z9 (O7_4.drop 224) = true := by decide +kernel
theorem cert7_4 : run z9 O7_4 = true := firstRows (joined row7_4_0 (joined row7_4_32 (joined row7_4_64 (joined row7_4_96 (joined row7_4_128 (joined row7_4_160 (joined row7_4_192 row7_4_224)))))))
#print axioms cert7_4
theorem row7_5_0 : run z9 ((O7_5.drop 0).take 32) = true := by decide +kernel
theorem row7_5_32 : run z9 ((O7_5.drop 32).take 32) = true := by decide +kernel
theorem row7_5_64 : run z9 ((O7_5.drop 64).take 32) = true := by decide +kernel
theorem row7_5_96 : run z9 ((O7_5.drop 96).take 32) = true := by decide +kernel
theorem row7_5_128 : run z9 ((O7_5.drop 128).take 32) = true := by decide +kernel
theorem row7_5_160 : run z9 ((O7_5.drop 160).take 32) = true := by decide +kernel
theorem row7_5_192 : run z9 ((O7_5.drop 192).take 32) = true := by decide +kernel
theorem row7_5_224 : run z9 (O7_5.drop 224) = true := by decide +kernel
theorem cert7_5 : run z9 O7_5 = true := firstRows (joined row7_5_0 (joined row7_5_32 (joined row7_5_64 (joined row7_5_96 (joined row7_5_128 (joined row7_5_160 (joined row7_5_192 row7_5_224)))))))
#print axioms cert7_5
theorem row7_6_0 : run z9 ((O7_6.drop 0).take 32) = true := by decide +kernel
theorem row7_6_32 : run z9 ((O7_6.drop 32).take 32) = true := by decide +kernel
theorem row7_6_64 : run z9 ((O7_6.drop 64).take 32) = true := by decide +kernel
theorem row7_6_96 : run z9 ((O7_6.drop 96).take 32) = true := by decide +kernel
theorem row7_6_128 : run z9 ((O7_6.drop 128).take 32) = true := by decide +kernel
theorem row7_6_160 : run z9 ((O7_6.drop 160).take 32) = true := by decide +kernel
theorem row7_6_192 : run z9 ((O7_6.drop 192).take 32) = true := by decide +kernel
theorem row7_6_224 : run z9 (O7_6.drop 224) = true := by decide +kernel
theorem cert7_6 : run z9 O7_6 = true := firstRows (joined row7_6_0 (joined row7_6_32 (joined row7_6_64 (joined row7_6_96 (joined row7_6_128 (joined row7_6_160 (joined row7_6_192 row7_6_224)))))))
#print axioms cert7_6
theorem row7_7_0 : run z9 ((O7_7.drop 0).take 32) = true := by decide +kernel
theorem row7_7_32 : run z9 ((O7_7.drop 32).take 32) = true := by decide +kernel
theorem row7_7_64 : run z9 ((O7_7.drop 64).take 32) = true := by decide +kernel
theorem row7_7_96 : run z9 ((O7_7.drop 96).take 32) = true := by decide +kernel
theorem row7_7_128 : run z9 ((O7_7.drop 128).take 32) = true := by decide +kernel
theorem row7_7_160 : run z9 ((O7_7.drop 160).take 32) = true := by decide +kernel
theorem row7_7_192 : run z9 ((O7_7.drop 192).take 32) = true := by decide +kernel
theorem row7_7_224 : run z9 (O7_7.drop 224) = true := by decide +kernel
theorem cert7_7 : run z9 O7_7 = true := firstRows (joined row7_7_0 (joined row7_7_32 (joined row7_7_64 (joined row7_7_96 (joined row7_7_128 (joined row7_7_160 (joined row7_7_192 row7_7_224)))))))
#print axioms cert7_7

end Erdos939.C62
