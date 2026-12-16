import C62Odds
import C62Z3
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row13_12_0 : run z3 ((O13_12.drop 0).take 32) = true := by decide +kernel
theorem row13_12_32 : run z3 ((O13_12.drop 32).take 32) = true := by decide +kernel
theorem row13_12_64 : run z3 ((O13_12.drop 64).take 32) = true := by decide +kernel
theorem row13_12_96 : run z3 ((O13_12.drop 96).take 32) = true := by decide +kernel
theorem row13_12_128 : run z3 ((O13_12.drop 128).take 32) = true := by decide +kernel
theorem row13_12_160 : run z3 ((O13_12.drop 160).take 32) = true := by decide +kernel
theorem row13_12_192 : run z3 ((O13_12.drop 192).take 32) = true := by decide +kernel
theorem row13_12_224 : run z3 (O13_12.drop 224) = true := by decide +kernel
theorem cert13_12 : run z3 O13_12 = true := firstRows (joined row13_12_0 (joined row13_12_32 (joined row13_12_64 (joined row13_12_96 (joined row13_12_128 (joined row13_12_160 (joined row13_12_192 row13_12_224)))))))
#print axioms cert13_12
theorem row13_13_0 : run z3 ((O13_13.drop 0).take 32) = true := by decide +kernel
theorem row13_13_32 : run z3 ((O13_13.drop 32).take 32) = true := by decide +kernel
theorem row13_13_64 : run z3 ((O13_13.drop 64).take 32) = true := by decide +kernel
theorem row13_13_96 : run z3 ((O13_13.drop 96).take 32) = true := by decide +kernel
theorem row13_13_128 : run z3 ((O13_13.drop 128).take 32) = true := by decide +kernel
theorem row13_13_160 : run z3 ((O13_13.drop 160).take 32) = true := by decide +kernel
theorem row13_13_192 : run z3 ((O13_13.drop 192).take 32) = true := by decide +kernel
theorem row13_13_224 : run z3 (O13_13.drop 224) = true := by decide +kernel
theorem cert13_13 : run z3 O13_13 = true := firstRows (joined row13_13_0 (joined row13_13_32 (joined row13_13_64 (joined row13_13_96 (joined row13_13_128 (joined row13_13_160 (joined row13_13_192 row13_13_224)))))))
#print axioms cert13_13
theorem row13_14_0 : run z3 ((O13_14.drop 0).take 32) = true := by decide +kernel
theorem row13_14_32 : run z3 ((O13_14.drop 32).take 32) = true := by decide +kernel
theorem row13_14_64 : run z3 ((O13_14.drop 64).take 32) = true := by decide +kernel
theorem row13_14_96 : run z3 ((O13_14.drop 96).take 32) = true := by decide +kernel
theorem row13_14_128 : run z3 ((O13_14.drop 128).take 32) = true := by decide +kernel
theorem row13_14_160 : run z3 ((O13_14.drop 160).take 32) = true := by decide +kernel
theorem row13_14_192 : run z3 ((O13_14.drop 192).take 32) = true := by decide +kernel
theorem row13_14_224 : run z3 (O13_14.drop 224) = true := by decide +kernel
theorem cert13_14 : run z3 O13_14 = true := firstRows (joined row13_14_0 (joined row13_14_32 (joined row13_14_64 (joined row13_14_96 (joined row13_14_128 (joined row13_14_160 (joined row13_14_192 row13_14_224)))))))
#print axioms cert13_14
theorem row13_15_0 : run z3 ((O13_15.drop 0).take 32) = true := by decide +kernel
theorem row13_15_32 : run z3 ((O13_15.drop 32).take 32) = true := by decide +kernel
theorem row13_15_64 : run z3 ((O13_15.drop 64).take 32) = true := by decide +kernel
theorem row13_15_96 : run z3 ((O13_15.drop 96).take 32) = true := by decide +kernel
theorem row13_15_128 : run z3 ((O13_15.drop 128).take 32) = true := by decide +kernel
theorem row13_15_160 : run z3 ((O13_15.drop 160).take 32) = true := by decide +kernel
theorem row13_15_192 : run z3 ((O13_15.drop 192).take 32) = true := by decide +kernel
theorem row13_15_224 : run z3 (O13_15.drop 224) = true := by decide +kernel
theorem cert13_15 : run z3 O13_15 = true := firstRows (joined row13_15_0 (joined row13_15_32 (joined row13_15_64 (joined row13_15_96 (joined row13_15_128 (joined row13_15_160 (joined row13_15_192 row13_15_224)))))))
#print axioms cert13_15

end Erdos939.C62
