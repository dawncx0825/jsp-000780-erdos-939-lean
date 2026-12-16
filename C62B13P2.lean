import C62Odds
import C62Z3
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row13_8_0 : run z3 ((O13_8.drop 0).take 32) = true := by decide +kernel
theorem row13_8_32 : run z3 ((O13_8.drop 32).take 32) = true := by decide +kernel
theorem row13_8_64 : run z3 ((O13_8.drop 64).take 32) = true := by decide +kernel
theorem row13_8_96 : run z3 ((O13_8.drop 96).take 32) = true := by decide +kernel
theorem row13_8_128 : run z3 ((O13_8.drop 128).take 32) = true := by decide +kernel
theorem row13_8_160 : run z3 ((O13_8.drop 160).take 32) = true := by decide +kernel
theorem row13_8_192 : run z3 ((O13_8.drop 192).take 32) = true := by decide +kernel
theorem row13_8_224 : run z3 (O13_8.drop 224) = true := by decide +kernel
theorem cert13_8 : run z3 O13_8 = true := firstRows (joined row13_8_0 (joined row13_8_32 (joined row13_8_64 (joined row13_8_96 (joined row13_8_128 (joined row13_8_160 (joined row13_8_192 row13_8_224)))))))
#print axioms cert13_8
theorem row13_9_0 : run z3 ((O13_9.drop 0).take 32) = true := by decide +kernel
theorem row13_9_32 : run z3 ((O13_9.drop 32).take 32) = true := by decide +kernel
theorem row13_9_64 : run z3 ((O13_9.drop 64).take 32) = true := by decide +kernel
theorem row13_9_96 : run z3 ((O13_9.drop 96).take 32) = true := by decide +kernel
theorem row13_9_128 : run z3 ((O13_9.drop 128).take 32) = true := by decide +kernel
theorem row13_9_160 : run z3 ((O13_9.drop 160).take 32) = true := by decide +kernel
theorem row13_9_192 : run z3 ((O13_9.drop 192).take 32) = true := by decide +kernel
theorem row13_9_224 : run z3 (O13_9.drop 224) = true := by decide +kernel
theorem cert13_9 : run z3 O13_9 = true := firstRows (joined row13_9_0 (joined row13_9_32 (joined row13_9_64 (joined row13_9_96 (joined row13_9_128 (joined row13_9_160 (joined row13_9_192 row13_9_224)))))))
#print axioms cert13_9
theorem row13_10_0 : run z3 ((O13_10.drop 0).take 32) = true := by decide +kernel
theorem row13_10_32 : run z3 ((O13_10.drop 32).take 32) = true := by decide +kernel
theorem row13_10_64 : run z3 ((O13_10.drop 64).take 32) = true := by decide +kernel
theorem row13_10_96 : run z3 ((O13_10.drop 96).take 32) = true := by decide +kernel
theorem row13_10_128 : run z3 ((O13_10.drop 128).take 32) = true := by decide +kernel
theorem row13_10_160 : run z3 ((O13_10.drop 160).take 32) = true := by decide +kernel
theorem row13_10_192 : run z3 ((O13_10.drop 192).take 32) = true := by decide +kernel
theorem row13_10_224 : run z3 (O13_10.drop 224) = true := by decide +kernel
theorem cert13_10 : run z3 O13_10 = true := firstRows (joined row13_10_0 (joined row13_10_32 (joined row13_10_64 (joined row13_10_96 (joined row13_10_128 (joined row13_10_160 (joined row13_10_192 row13_10_224)))))))
#print axioms cert13_10
theorem row13_11_0 : run z3 ((O13_11.drop 0).take 32) = true := by decide +kernel
theorem row13_11_32 : run z3 ((O13_11.drop 32).take 32) = true := by decide +kernel
theorem row13_11_64 : run z3 ((O13_11.drop 64).take 32) = true := by decide +kernel
theorem row13_11_96 : run z3 ((O13_11.drop 96).take 32) = true := by decide +kernel
theorem row13_11_128 : run z3 ((O13_11.drop 128).take 32) = true := by decide +kernel
theorem row13_11_160 : run z3 ((O13_11.drop 160).take 32) = true := by decide +kernel
theorem row13_11_192 : run z3 ((O13_11.drop 192).take 32) = true := by decide +kernel
theorem row13_11_224 : run z3 (O13_11.drop 224) = true := by decide +kernel
theorem cert13_11 : run z3 O13_11 = true := firstRows (joined row13_11_0 (joined row13_11_32 (joined row13_11_64 (joined row13_11_96 (joined row13_11_128 (joined row13_11_160 (joined row13_11_192 row13_11_224)))))))
#print axioms cert13_11

end Erdos939.C62
