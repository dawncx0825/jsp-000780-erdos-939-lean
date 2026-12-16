import C62Odds
import C62Z1
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row15_0_0 : run z1 ((O15_0.drop 0).take 32) = true := by decide +kernel
theorem row15_0_32 : run z1 ((O15_0.drop 32).take 32) = true := by decide +kernel
theorem row15_0_64 : run z1 ((O15_0.drop 64).take 32) = true := by decide +kernel
theorem row15_0_96 : run z1 ((O15_0.drop 96).take 32) = true := by decide +kernel
theorem row15_0_128 : run z1 ((O15_0.drop 128).take 32) = true := by decide +kernel
theorem row15_0_160 : run z1 ((O15_0.drop 160).take 32) = true := by decide +kernel
theorem row15_0_192 : run z1 ((O15_0.drop 192).take 32) = true := by decide +kernel
theorem row15_0_224 : run z1 (O15_0.drop 224) = true := by decide +kernel
theorem cert15_0 : run z1 O15_0 = true := firstRows (joined row15_0_0 (joined row15_0_32 (joined row15_0_64 (joined row15_0_96 (joined row15_0_128 (joined row15_0_160 (joined row15_0_192 row15_0_224)))))))
#print axioms cert15_0
theorem row15_1_0 : run z1 ((O15_1.drop 0).take 32) = true := by decide +kernel
theorem row15_1_32 : run z1 ((O15_1.drop 32).take 32) = true := by decide +kernel
theorem row15_1_64 : run z1 ((O15_1.drop 64).take 32) = true := by decide +kernel
theorem row15_1_96 : run z1 ((O15_1.drop 96).take 32) = true := by decide +kernel
theorem row15_1_128 : run z1 ((O15_1.drop 128).take 32) = true := by decide +kernel
theorem row15_1_160 : run z1 ((O15_1.drop 160).take 32) = true := by decide +kernel
theorem row15_1_192 : run z1 ((O15_1.drop 192).take 32) = true := by decide +kernel
theorem row15_1_224 : run z1 (O15_1.drop 224) = true := by decide +kernel
theorem cert15_1 : run z1 O15_1 = true := firstRows (joined row15_1_0 (joined row15_1_32 (joined row15_1_64 (joined row15_1_96 (joined row15_1_128 (joined row15_1_160 (joined row15_1_192 row15_1_224)))))))
#print axioms cert15_1
theorem row15_2_0 : run z1 ((O15_2.drop 0).take 32) = true := by decide +kernel
theorem row15_2_32 : run z1 ((O15_2.drop 32).take 32) = true := by decide +kernel
theorem row15_2_64 : run z1 ((O15_2.drop 64).take 32) = true := by decide +kernel
theorem row15_2_96 : run z1 ((O15_2.drop 96).take 32) = true := by decide +kernel
theorem row15_2_128 : run z1 ((O15_2.drop 128).take 32) = true := by decide +kernel
theorem row15_2_160 : run z1 ((O15_2.drop 160).take 32) = true := by decide +kernel
theorem row15_2_192 : run z1 ((O15_2.drop 192).take 32) = true := by decide +kernel
theorem row15_2_224 : run z1 (O15_2.drop 224) = true := by decide +kernel
theorem cert15_2 : run z1 O15_2 = true := firstRows (joined row15_2_0 (joined row15_2_32 (joined row15_2_64 (joined row15_2_96 (joined row15_2_128 (joined row15_2_160 (joined row15_2_192 row15_2_224)))))))
#print axioms cert15_2
theorem row15_3_0 : run z1 ((O15_3.drop 0).take 32) = true := by decide +kernel
theorem row15_3_32 : run z1 ((O15_3.drop 32).take 32) = true := by decide +kernel
theorem row15_3_64 : run z1 ((O15_3.drop 64).take 32) = true := by decide +kernel
theorem row15_3_96 : run z1 ((O15_3.drop 96).take 32) = true := by decide +kernel
theorem row15_3_128 : run z1 ((O15_3.drop 128).take 32) = true := by decide +kernel
theorem row15_3_160 : run z1 ((O15_3.drop 160).take 32) = true := by decide +kernel
theorem row15_3_192 : run z1 ((O15_3.drop 192).take 32) = true := by decide +kernel
theorem row15_3_224 : run z1 (O15_3.drop 224) = true := by decide +kernel
theorem cert15_3 : run z1 O15_3 = true := firstRows (joined row15_3_0 (joined row15_3_32 (joined row15_3_64 (joined row15_3_96 (joined row15_3_128 (joined row15_3_160 (joined row15_3_192 row15_3_224)))))))
#print axioms cert15_3

end Erdos939.C62
