import C62Odds
import C62Z3
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row13_4_0 : run z3 ((O13_4.drop 0).take 32) = true := by decide +kernel
theorem row13_4_32 : run z3 ((O13_4.drop 32).take 32) = true := by decide +kernel
theorem row13_4_64 : run z3 ((O13_4.drop 64).take 32) = true := by decide +kernel
theorem row13_4_96 : run z3 ((O13_4.drop 96).take 32) = true := by decide +kernel
theorem row13_4_128 : run z3 ((O13_4.drop 128).take 32) = true := by decide +kernel
theorem row13_4_160 : run z3 ((O13_4.drop 160).take 32) = true := by decide +kernel
theorem row13_4_192 : run z3 ((O13_4.drop 192).take 32) = true := by decide +kernel
theorem row13_4_224 : run z3 (O13_4.drop 224) = true := by decide +kernel
theorem cert13_4 : run z3 O13_4 = true := firstRows (joined row13_4_0 (joined row13_4_32 (joined row13_4_64 (joined row13_4_96 (joined row13_4_128 (joined row13_4_160 (joined row13_4_192 row13_4_224)))))))
#print axioms cert13_4
theorem row13_5_0 : run z3 ((O13_5.drop 0).take 32) = true := by decide +kernel
theorem row13_5_32 : run z3 ((O13_5.drop 32).take 32) = true := by decide +kernel
theorem row13_5_64 : run z3 ((O13_5.drop 64).take 32) = true := by decide +kernel
theorem row13_5_96 : run z3 ((O13_5.drop 96).take 32) = true := by decide +kernel
theorem row13_5_128 : run z3 ((O13_5.drop 128).take 32) = true := by decide +kernel
theorem row13_5_160 : run z3 ((O13_5.drop 160).take 32) = true := by decide +kernel
theorem row13_5_192 : run z3 ((O13_5.drop 192).take 32) = true := by decide +kernel
theorem row13_5_224 : run z3 (O13_5.drop 224) = true := by decide +kernel
theorem cert13_5 : run z3 O13_5 = true := firstRows (joined row13_5_0 (joined row13_5_32 (joined row13_5_64 (joined row13_5_96 (joined row13_5_128 (joined row13_5_160 (joined row13_5_192 row13_5_224)))))))
#print axioms cert13_5
theorem row13_6_0 : run z3 ((O13_6.drop 0).take 32) = true := by decide +kernel
theorem row13_6_32 : run z3 ((O13_6.drop 32).take 32) = true := by decide +kernel
theorem row13_6_64 : run z3 ((O13_6.drop 64).take 32) = true := by decide +kernel
theorem row13_6_96 : run z3 ((O13_6.drop 96).take 32) = true := by decide +kernel
theorem row13_6_128 : run z3 ((O13_6.drop 128).take 32) = true := by decide +kernel
theorem row13_6_160 : run z3 ((O13_6.drop 160).take 32) = true := by decide +kernel
theorem row13_6_192 : run z3 ((O13_6.drop 192).take 32) = true := by decide +kernel
theorem row13_6_224 : run z3 (O13_6.drop 224) = true := by decide +kernel
theorem cert13_6 : run z3 O13_6 = true := firstRows (joined row13_6_0 (joined row13_6_32 (joined row13_6_64 (joined row13_6_96 (joined row13_6_128 (joined row13_6_160 (joined row13_6_192 row13_6_224)))))))
#print axioms cert13_6
theorem row13_7_0 : run z3 ((O13_7.drop 0).take 32) = true := by decide +kernel
theorem row13_7_32 : run z3 ((O13_7.drop 32).take 32) = true := by decide +kernel
theorem row13_7_64 : run z3 ((O13_7.drop 64).take 32) = true := by decide +kernel
theorem row13_7_96 : run z3 ((O13_7.drop 96).take 32) = true := by decide +kernel
theorem row13_7_128 : run z3 ((O13_7.drop 128).take 32) = true := by decide +kernel
theorem row13_7_160 : run z3 ((O13_7.drop 160).take 32) = true := by decide +kernel
theorem row13_7_192 : run z3 ((O13_7.drop 192).take 32) = true := by decide +kernel
theorem row13_7_224 : run z3 (O13_7.drop 224) = true := by decide +kernel
theorem cert13_7 : run z3 O13_7 = true := firstRows (joined row13_7_0 (joined row13_7_32 (joined row13_7_64 (joined row13_7_96 (joined row13_7_128 (joined row13_7_160 (joined row13_7_192 row13_7_224)))))))
#print axioms cert13_7

end Erdos939.C62
