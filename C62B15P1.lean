import C62Odds
import C62Z1
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row15_4_0 : run z1 ((O15_4.drop 0).take 32) = true := by decide +kernel
theorem row15_4_32 : run z1 ((O15_4.drop 32).take 32) = true := by decide +kernel
theorem row15_4_64 : run z1 ((O15_4.drop 64).take 32) = true := by decide +kernel
theorem row15_4_96 : run z1 ((O15_4.drop 96).take 32) = true := by decide +kernel
theorem row15_4_128 : run z1 ((O15_4.drop 128).take 32) = true := by decide +kernel
theorem row15_4_160 : run z1 ((O15_4.drop 160).take 32) = true := by decide +kernel
theorem row15_4_192 : run z1 ((O15_4.drop 192).take 32) = true := by decide +kernel
theorem row15_4_224 : run z1 (O15_4.drop 224) = true := by decide +kernel
theorem cert15_4 : run z1 O15_4 = true := firstRows (joined row15_4_0 (joined row15_4_32 (joined row15_4_64 (joined row15_4_96 (joined row15_4_128 (joined row15_4_160 (joined row15_4_192 row15_4_224)))))))
#print axioms cert15_4
theorem row15_5_0 : run z1 ((O15_5.drop 0).take 32) = true := by decide +kernel
theorem row15_5_32 : run z1 ((O15_5.drop 32).take 32) = true := by decide +kernel
theorem row15_5_64 : run z1 ((O15_5.drop 64).take 32) = true := by decide +kernel
theorem row15_5_96 : run z1 ((O15_5.drop 96).take 32) = true := by decide +kernel
theorem row15_5_128 : run z1 ((O15_5.drop 128).take 32) = true := by decide +kernel
theorem row15_5_160 : run z1 ((O15_5.drop 160).take 32) = true := by decide +kernel
theorem row15_5_192 : run z1 ((O15_5.drop 192).take 32) = true := by decide +kernel
theorem row15_5_224 : run z1 (O15_5.drop 224) = true := by decide +kernel
theorem cert15_5 : run z1 O15_5 = true := firstRows (joined row15_5_0 (joined row15_5_32 (joined row15_5_64 (joined row15_5_96 (joined row15_5_128 (joined row15_5_160 (joined row15_5_192 row15_5_224)))))))
#print axioms cert15_5
theorem row15_6_0 : run z1 ((O15_6.drop 0).take 32) = true := by decide +kernel
theorem row15_6_32 : run z1 ((O15_6.drop 32).take 32) = true := by decide +kernel
theorem row15_6_64 : run z1 ((O15_6.drop 64).take 32) = true := by decide +kernel
theorem row15_6_96 : run z1 ((O15_6.drop 96).take 32) = true := by decide +kernel
theorem row15_6_128 : run z1 ((O15_6.drop 128).take 32) = true := by decide +kernel
theorem row15_6_160 : run z1 ((O15_6.drop 160).take 32) = true := by decide +kernel
theorem row15_6_192 : run z1 ((O15_6.drop 192).take 32) = true := by decide +kernel
theorem row15_6_224 : run z1 (O15_6.drop 224) = true := by decide +kernel
theorem cert15_6 : run z1 O15_6 = true := firstRows (joined row15_6_0 (joined row15_6_32 (joined row15_6_64 (joined row15_6_96 (joined row15_6_128 (joined row15_6_160 (joined row15_6_192 row15_6_224)))))))
#print axioms cert15_6
theorem row15_7_0 : run z1 ((O15_7.drop 0).take 32) = true := by decide +kernel
theorem row15_7_32 : run z1 ((O15_7.drop 32).take 32) = true := by decide +kernel
theorem row15_7_64 : run z1 ((O15_7.drop 64).take 32) = true := by decide +kernel
theorem row15_7_96 : run z1 ((O15_7.drop 96).take 32) = true := by decide +kernel
theorem row15_7_128 : run z1 ((O15_7.drop 128).take 32) = true := by decide +kernel
theorem row15_7_160 : run z1 ((O15_7.drop 160).take 32) = true := by decide +kernel
theorem row15_7_192 : run z1 ((O15_7.drop 192).take 32) = true := by decide +kernel
theorem row15_7_224 : run z1 (O15_7.drop 224) = true := by decide +kernel
theorem cert15_7 : run z1 O15_7 = true := firstRows (joined row15_7_0 (joined row15_7_32 (joined row15_7_64 (joined row15_7_96 (joined row15_7_128 (joined row15_7_160 (joined row15_7_192 row15_7_224)))))))
#print axioms cert15_7

end Erdos939.C62
