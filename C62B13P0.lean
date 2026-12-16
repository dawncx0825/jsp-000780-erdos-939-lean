import C62Odds
import C62Z3
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row13_0_0 : run z3 ((O13_0.drop 0).take 32) = true := by decide +kernel
theorem row13_0_32 : run z3 ((O13_0.drop 32).take 32) = true := by decide +kernel
theorem row13_0_64 : run z3 ((O13_0.drop 64).take 32) = true := by decide +kernel
theorem row13_0_96 : run z3 ((O13_0.drop 96).take 32) = true := by decide +kernel
theorem row13_0_128 : run z3 ((O13_0.drop 128).take 32) = true := by decide +kernel
theorem row13_0_160 : run z3 ((O13_0.drop 160).take 32) = true := by decide +kernel
theorem row13_0_192 : run z3 ((O13_0.drop 192).take 32) = true := by decide +kernel
theorem row13_0_224 : run z3 (O13_0.drop 224) = true := by decide +kernel
theorem cert13_0 : run z3 O13_0 = true := firstRows (joined row13_0_0 (joined row13_0_32 (joined row13_0_64 (joined row13_0_96 (joined row13_0_128 (joined row13_0_160 (joined row13_0_192 row13_0_224)))))))
#print axioms cert13_0
theorem row13_1_0 : run z3 ((O13_1.drop 0).take 32) = true := by decide +kernel
theorem row13_1_32 : run z3 ((O13_1.drop 32).take 32) = true := by decide +kernel
theorem row13_1_64 : run z3 ((O13_1.drop 64).take 32) = true := by decide +kernel
theorem row13_1_96 : run z3 ((O13_1.drop 96).take 32) = true := by decide +kernel
theorem row13_1_128 : run z3 ((O13_1.drop 128).take 32) = true := by decide +kernel
theorem row13_1_160 : run z3 ((O13_1.drop 160).take 32) = true := by decide +kernel
theorem row13_1_192 : run z3 ((O13_1.drop 192).take 32) = true := by decide +kernel
theorem row13_1_224 : run z3 (O13_1.drop 224) = true := by decide +kernel
theorem cert13_1 : run z3 O13_1 = true := firstRows (joined row13_1_0 (joined row13_1_32 (joined row13_1_64 (joined row13_1_96 (joined row13_1_128 (joined row13_1_160 (joined row13_1_192 row13_1_224)))))))
#print axioms cert13_1
theorem row13_2_0 : run z3 ((O13_2.drop 0).take 32) = true := by decide +kernel
theorem row13_2_32 : run z3 ((O13_2.drop 32).take 32) = true := by decide +kernel
theorem row13_2_64 : run z3 ((O13_2.drop 64).take 32) = true := by decide +kernel
theorem row13_2_96 : run z3 ((O13_2.drop 96).take 32) = true := by decide +kernel
theorem row13_2_128 : run z3 ((O13_2.drop 128).take 32) = true := by decide +kernel
theorem row13_2_160 : run z3 ((O13_2.drop 160).take 32) = true := by decide +kernel
theorem row13_2_192 : run z3 ((O13_2.drop 192).take 32) = true := by decide +kernel
theorem row13_2_224 : run z3 (O13_2.drop 224) = true := by decide +kernel
theorem cert13_2 : run z3 O13_2 = true := firstRows (joined row13_2_0 (joined row13_2_32 (joined row13_2_64 (joined row13_2_96 (joined row13_2_128 (joined row13_2_160 (joined row13_2_192 row13_2_224)))))))
#print axioms cert13_2
theorem row13_3_0 : run z3 ((O13_3.drop 0).take 32) = true := by decide +kernel
theorem row13_3_32 : run z3 ((O13_3.drop 32).take 32) = true := by decide +kernel
theorem row13_3_64 : run z3 ((O13_3.drop 64).take 32) = true := by decide +kernel
theorem row13_3_96 : run z3 ((O13_3.drop 96).take 32) = true := by decide +kernel
theorem row13_3_128 : run z3 ((O13_3.drop 128).take 32) = true := by decide +kernel
theorem row13_3_160 : run z3 ((O13_3.drop 160).take 32) = true := by decide +kernel
theorem row13_3_192 : run z3 ((O13_3.drop 192).take 32) = true := by decide +kernel
theorem row13_3_224 : run z3 (O13_3.drop 224) = true := by decide +kernel
theorem cert13_3 : run z3 O13_3 = true := firstRows (joined row13_3_0 (joined row13_3_32 (joined row13_3_64 (joined row13_3_96 (joined row13_3_128 (joined row13_3_160 (joined row13_3_192 row13_3_224)))))))
#print axioms cert13_3

end Erdos939.C62
