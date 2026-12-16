import C62Odds
import C62Z11
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row5_0_0 : run z11 ((O5_0.drop 0).take 32) = true := by decide +kernel
theorem row5_0_32 : run z11 ((O5_0.drop 32).take 32) = true := by decide +kernel
theorem row5_0_64 : run z11 ((O5_0.drop 64).take 32) = true := by decide +kernel
theorem row5_0_96 : run z11 ((O5_0.drop 96).take 32) = true := by decide +kernel
theorem row5_0_128 : run z11 ((O5_0.drop 128).take 32) = true := by decide +kernel
theorem row5_0_160 : run z11 ((O5_0.drop 160).take 32) = true := by decide +kernel
theorem row5_0_192 : run z11 ((O5_0.drop 192).take 32) = true := by decide +kernel
theorem row5_0_224 : run z11 (O5_0.drop 224) = true := by decide +kernel
theorem cert5_0 : run z11 O5_0 = true := firstRows (joined row5_0_0 (joined row5_0_32 (joined row5_0_64 (joined row5_0_96 (joined row5_0_128 (joined row5_0_160 (joined row5_0_192 row5_0_224)))))))
#print axioms cert5_0
theorem row5_1_0 : run z11 ((O5_1.drop 0).take 32) = true := by decide +kernel
theorem row5_1_32 : run z11 ((O5_1.drop 32).take 32) = true := by decide +kernel
theorem row5_1_64 : run z11 ((O5_1.drop 64).take 32) = true := by decide +kernel
theorem row5_1_96 : run z11 ((O5_1.drop 96).take 32) = true := by decide +kernel
theorem row5_1_128 : run z11 ((O5_1.drop 128).take 32) = true := by decide +kernel
theorem row5_1_160 : run z11 ((O5_1.drop 160).take 32) = true := by decide +kernel
theorem row5_1_192 : run z11 ((O5_1.drop 192).take 32) = true := by decide +kernel
theorem row5_1_224 : run z11 (O5_1.drop 224) = true := by decide +kernel
theorem cert5_1 : run z11 O5_1 = true := firstRows (joined row5_1_0 (joined row5_1_32 (joined row5_1_64 (joined row5_1_96 (joined row5_1_128 (joined row5_1_160 (joined row5_1_192 row5_1_224)))))))
#print axioms cert5_1
theorem row5_2_0 : run z11 ((O5_2.drop 0).take 32) = true := by decide +kernel
theorem row5_2_32 : run z11 ((O5_2.drop 32).take 32) = true := by decide +kernel
theorem row5_2_64 : run z11 ((O5_2.drop 64).take 32) = true := by decide +kernel
theorem row5_2_96 : run z11 ((O5_2.drop 96).take 32) = true := by decide +kernel
theorem row5_2_128 : run z11 ((O5_2.drop 128).take 32) = true := by decide +kernel
theorem row5_2_160 : run z11 ((O5_2.drop 160).take 32) = true := by decide +kernel
theorem row5_2_192 : run z11 ((O5_2.drop 192).take 32) = true := by decide +kernel
theorem row5_2_224 : run z11 (O5_2.drop 224) = true := by decide +kernel
theorem cert5_2 : run z11 O5_2 = true := firstRows (joined row5_2_0 (joined row5_2_32 (joined row5_2_64 (joined row5_2_96 (joined row5_2_128 (joined row5_2_160 (joined row5_2_192 row5_2_224)))))))
#print axioms cert5_2
theorem row5_3_0 : run z11 ((O5_3.drop 0).take 32) = true := by decide +kernel
theorem row5_3_32 : run z11 ((O5_3.drop 32).take 32) = true := by decide +kernel
theorem row5_3_64 : run z11 ((O5_3.drop 64).take 32) = true := by decide +kernel
theorem row5_3_96 : run z11 ((O5_3.drop 96).take 32) = true := by decide +kernel
theorem row5_3_128 : run z11 ((O5_3.drop 128).take 32) = true := by decide +kernel
theorem row5_3_160 : run z11 ((O5_3.drop 160).take 32) = true := by decide +kernel
theorem row5_3_192 : run z11 ((O5_3.drop 192).take 32) = true := by decide +kernel
theorem row5_3_224 : run z11 (O5_3.drop 224) = true := by decide +kernel
theorem cert5_3 : run z11 O5_3 = true := firstRows (joined row5_3_0 (joined row5_3_32 (joined row5_3_64 (joined row5_3_96 (joined row5_3_128 (joined row5_3_160 (joined row5_3_192 row5_3_224)))))))
#print axioms cert5_3

end Erdos939.C62
