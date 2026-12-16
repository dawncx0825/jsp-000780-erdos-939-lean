import C62Odds
import C62Z3
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row13_20_0 : run z3 ((O13_20.drop 0).take 32) = true := by decide +kernel
theorem row13_20_32 : run z3 ((O13_20.drop 32).take 32) = true := by decide +kernel
theorem row13_20_64 : run z3 ((O13_20.drop 64).take 32) = true := by decide +kernel
theorem row13_20_96 : run z3 ((O13_20.drop 96).take 32) = true := by decide +kernel
theorem row13_20_128 : run z3 ((O13_20.drop 128).take 32) = true := by decide +kernel
theorem row13_20_160 : run z3 ((O13_20.drop 160).take 32) = true := by decide +kernel
theorem row13_20_192 : run z3 ((O13_20.drop 192).take 32) = true := by decide +kernel
theorem row13_20_224 : run z3 (O13_20.drop 224) = true := by decide +kernel
theorem cert13_20 : run z3 O13_20 = true := firstRows (joined row13_20_0 (joined row13_20_32 (joined row13_20_64 (joined row13_20_96 (joined row13_20_128 (joined row13_20_160 (joined row13_20_192 row13_20_224)))))))
#print axioms cert13_20
theorem row13_21_0 : run z3 ((O13_21.drop 0).take 32) = true := by decide +kernel
theorem row13_21_32 : run z3 ((O13_21.drop 32).take 32) = true := by decide +kernel
theorem row13_21_64 : run z3 ((O13_21.drop 64).take 32) = true := by decide +kernel
theorem row13_21_96 : run z3 ((O13_21.drop 96).take 32) = true := by decide +kernel
theorem row13_21_128 : run z3 ((O13_21.drop 128).take 32) = true := by decide +kernel
theorem row13_21_160 : run z3 ((O13_21.drop 160).take 32) = true := by decide +kernel
theorem row13_21_192 : run z3 ((O13_21.drop 192).take 32) = true := by decide +kernel
theorem row13_21_224 : run z3 (O13_21.drop 224) = true := by decide +kernel
theorem cert13_21 : run z3 O13_21 = true := firstRows (joined row13_21_0 (joined row13_21_32 (joined row13_21_64 (joined row13_21_96 (joined row13_21_128 (joined row13_21_160 (joined row13_21_192 row13_21_224)))))))
#print axioms cert13_21
theorem row13_22_0 : run z3 ((O13_22.drop 0).take 32) = true := by decide +kernel
theorem row13_22_32 : run z3 ((O13_22.drop 32).take 32) = true := by decide +kernel
theorem row13_22_64 : run z3 ((O13_22.drop 64).take 32) = true := by decide +kernel
theorem row13_22_96 : run z3 ((O13_22.drop 96).take 32) = true := by decide +kernel
theorem row13_22_128 : run z3 ((O13_22.drop 128).take 32) = true := by decide +kernel
theorem row13_22_160 : run z3 ((O13_22.drop 160).take 32) = true := by decide +kernel
theorem row13_22_192 : run z3 ((O13_22.drop 192).take 32) = true := by decide +kernel
theorem row13_22_224 : run z3 (O13_22.drop 224) = true := by decide +kernel
theorem cert13_22 : run z3 O13_22 = true := firstRows (joined row13_22_0 (joined row13_22_32 (joined row13_22_64 (joined row13_22_96 (joined row13_22_128 (joined row13_22_160 (joined row13_22_192 row13_22_224)))))))
#print axioms cert13_22
theorem row13_23_0 : run z3 ((O13_23.drop 0).take 32) = true := by decide +kernel
theorem row13_23_32 : run z3 ((O13_23.drop 32).take 32) = true := by decide +kernel
theorem row13_23_64 : run z3 ((O13_23.drop 64).take 32) = true := by decide +kernel
theorem row13_23_96 : run z3 ((O13_23.drop 96).take 32) = true := by decide +kernel
theorem row13_23_128 : run z3 ((O13_23.drop 128).take 32) = true := by decide +kernel
theorem row13_23_160 : run z3 ((O13_23.drop 160).take 32) = true := by decide +kernel
theorem row13_23_192 : run z3 ((O13_23.drop 192).take 32) = true := by decide +kernel
theorem row13_23_224 : run z3 (O13_23.drop 224) = true := by decide +kernel
theorem cert13_23 : run z3 O13_23 = true := firstRows (joined row13_23_0 (joined row13_23_32 (joined row13_23_64 (joined row13_23_96 (joined row13_23_128 (joined row13_23_160 (joined row13_23_192 row13_23_224)))))))
#print axioms cert13_23

end Erdos939.C62
