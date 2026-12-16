import C62Odds
import C62Z3
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row13_24_0 : run z3 ((O13_24.drop 0).take 32) = true := by decide +kernel
theorem row13_24_32 : run z3 ((O13_24.drop 32).take 32) = true := by decide +kernel
theorem row13_24_64 : run z3 ((O13_24.drop 64).take 32) = true := by decide +kernel
theorem row13_24_96 : run z3 ((O13_24.drop 96).take 32) = true := by decide +kernel
theorem row13_24_128 : run z3 ((O13_24.drop 128).take 32) = true := by decide +kernel
theorem row13_24_160 : run z3 ((O13_24.drop 160).take 32) = true := by decide +kernel
theorem row13_24_192 : run z3 ((O13_24.drop 192).take 32) = true := by decide +kernel
theorem row13_24_224 : run z3 (O13_24.drop 224) = true := by decide +kernel
theorem cert13_24 : run z3 O13_24 = true := firstRows (joined row13_24_0 (joined row13_24_32 (joined row13_24_64 (joined row13_24_96 (joined row13_24_128 (joined row13_24_160 (joined row13_24_192 row13_24_224)))))))
#print axioms cert13_24
theorem row13_25_0 : run z3 ((O13_25.drop 0).take 32) = true := by decide +kernel
theorem row13_25_32 : run z3 ((O13_25.drop 32).take 32) = true := by decide +kernel
theorem row13_25_64 : run z3 ((O13_25.drop 64).take 32) = true := by decide +kernel
theorem row13_25_96 : run z3 ((O13_25.drop 96).take 32) = true := by decide +kernel
theorem row13_25_128 : run z3 ((O13_25.drop 128).take 32) = true := by decide +kernel
theorem row13_25_160 : run z3 ((O13_25.drop 160).take 32) = true := by decide +kernel
theorem row13_25_192 : run z3 ((O13_25.drop 192).take 32) = true := by decide +kernel
theorem row13_25_224 : run z3 (O13_25.drop 224) = true := by decide +kernel
theorem cert13_25 : run z3 O13_25 = true := firstRows (joined row13_25_0 (joined row13_25_32 (joined row13_25_64 (joined row13_25_96 (joined row13_25_128 (joined row13_25_160 (joined row13_25_192 row13_25_224)))))))
#print axioms cert13_25
theorem row13_26_0 : run z3 ((O13_26.drop 0).take 32) = true := by decide +kernel
theorem row13_26_32 : run z3 ((O13_26.drop 32).take 32) = true := by decide +kernel
theorem row13_26_64 : run z3 ((O13_26.drop 64).take 32) = true := by decide +kernel
theorem row13_26_96 : run z3 ((O13_26.drop 96).take 32) = true := by decide +kernel
theorem row13_26_128 : run z3 ((O13_26.drop 128).take 32) = true := by decide +kernel
theorem row13_26_160 : run z3 ((O13_26.drop 160).take 32) = true := by decide +kernel
theorem row13_26_192 : run z3 ((O13_26.drop 192).take 32) = true := by decide +kernel
theorem row13_26_224 : run z3 (O13_26.drop 224) = true := by decide +kernel
theorem cert13_26 : run z3 O13_26 = true := firstRows (joined row13_26_0 (joined row13_26_32 (joined row13_26_64 (joined row13_26_96 (joined row13_26_128 (joined row13_26_160 (joined row13_26_192 row13_26_224)))))))
#print axioms cert13_26
theorem row13_27_0 : run z3 ((O13_27.drop 0).take 32) = true := by decide +kernel
theorem row13_27_32 : run z3 ((O13_27.drop 32).take 32) = true := by decide +kernel
theorem row13_27_64 : run z3 ((O13_27.drop 64).take 32) = true := by decide +kernel
theorem row13_27_96 : run z3 ((O13_27.drop 96).take 32) = true := by decide +kernel
theorem row13_27_128 : run z3 ((O13_27.drop 128).take 32) = true := by decide +kernel
theorem row13_27_160 : run z3 (O13_27.drop 160) = true := by decide +kernel
theorem cert13_27 : run z3 O13_27 = true := firstRows (joined row13_27_0 (joined row13_27_32 (joined row13_27_64 (joined row13_27_96 (joined row13_27_128 row13_27_160)))))
#print axioms cert13_27

end Erdos939.C62
