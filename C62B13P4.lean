import C62Odds
import C62Z3
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row13_16_0 : run z3 ((O13_16.drop 0).take 32) = true := by decide +kernel
theorem row13_16_32 : run z3 ((O13_16.drop 32).take 32) = true := by decide +kernel
theorem row13_16_64 : run z3 ((O13_16.drop 64).take 32) = true := by decide +kernel
theorem row13_16_96 : run z3 ((O13_16.drop 96).take 32) = true := by decide +kernel
theorem row13_16_128 : run z3 ((O13_16.drop 128).take 32) = true := by decide +kernel
theorem row13_16_160 : run z3 ((O13_16.drop 160).take 32) = true := by decide +kernel
theorem row13_16_192 : run z3 ((O13_16.drop 192).take 32) = true := by decide +kernel
theorem row13_16_224 : run z3 (O13_16.drop 224) = true := by decide +kernel
theorem cert13_16 : run z3 O13_16 = true := firstRows (joined row13_16_0 (joined row13_16_32 (joined row13_16_64 (joined row13_16_96 (joined row13_16_128 (joined row13_16_160 (joined row13_16_192 row13_16_224)))))))
#print axioms cert13_16
theorem row13_17_0 : run z3 ((O13_17.drop 0).take 32) = true := by decide +kernel
theorem row13_17_32 : run z3 ((O13_17.drop 32).take 32) = true := by decide +kernel
theorem row13_17_64 : run z3 ((O13_17.drop 64).take 32) = true := by decide +kernel
theorem row13_17_96 : run z3 ((O13_17.drop 96).take 32) = true := by decide +kernel
theorem row13_17_128 : run z3 ((O13_17.drop 128).take 32) = true := by decide +kernel
theorem row13_17_160 : run z3 ((O13_17.drop 160).take 32) = true := by decide +kernel
theorem row13_17_192 : run z3 ((O13_17.drop 192).take 32) = true := by decide +kernel
theorem row13_17_224 : run z3 (O13_17.drop 224) = true := by decide +kernel
theorem cert13_17 : run z3 O13_17 = true := firstRows (joined row13_17_0 (joined row13_17_32 (joined row13_17_64 (joined row13_17_96 (joined row13_17_128 (joined row13_17_160 (joined row13_17_192 row13_17_224)))))))
#print axioms cert13_17
theorem row13_18_0 : run z3 ((O13_18.drop 0).take 32) = true := by decide +kernel
theorem row13_18_32 : run z3 ((O13_18.drop 32).take 32) = true := by decide +kernel
theorem row13_18_64 : run z3 ((O13_18.drop 64).take 32) = true := by decide +kernel
theorem row13_18_96 : run z3 ((O13_18.drop 96).take 32) = true := by decide +kernel
theorem row13_18_128 : run z3 ((O13_18.drop 128).take 32) = true := by decide +kernel
theorem row13_18_160 : run z3 ((O13_18.drop 160).take 32) = true := by decide +kernel
theorem row13_18_192 : run z3 ((O13_18.drop 192).take 32) = true := by decide +kernel
theorem row13_18_224 : run z3 (O13_18.drop 224) = true := by decide +kernel
theorem cert13_18 : run z3 O13_18 = true := firstRows (joined row13_18_0 (joined row13_18_32 (joined row13_18_64 (joined row13_18_96 (joined row13_18_128 (joined row13_18_160 (joined row13_18_192 row13_18_224)))))))
#print axioms cert13_18
theorem row13_19_0 : run z3 ((O13_19.drop 0).take 32) = true := by decide +kernel
theorem row13_19_32 : run z3 ((O13_19.drop 32).take 32) = true := by decide +kernel
theorem row13_19_64 : run z3 ((O13_19.drop 64).take 32) = true := by decide +kernel
theorem row13_19_96 : run z3 ((O13_19.drop 96).take 32) = true := by decide +kernel
theorem row13_19_128 : run z3 ((O13_19.drop 128).take 32) = true := by decide +kernel
theorem row13_19_160 : run z3 ((O13_19.drop 160).take 32) = true := by decide +kernel
theorem row13_19_192 : run z3 ((O13_19.drop 192).take 32) = true := by decide +kernel
theorem row13_19_224 : run z3 (O13_19.drop 224) = true := by decide +kernel
theorem cert13_19 : run z3 O13_19 = true := firstRows (joined row13_19_0 (joined row13_19_32 (joined row13_19_64 (joined row13_19_96 (joined row13_19_128 (joined row13_19_160 (joined row13_19_192 row13_19_224)))))))
#print axioms cert13_19

end Erdos939.C62
