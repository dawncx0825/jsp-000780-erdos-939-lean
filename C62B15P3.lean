import C62Odds
import C62Z1
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row15_12_0 : run z1 ((O15_12.drop 0).take 32) = true := by decide +kernel
theorem row15_12_32 : run z1 ((O15_12.drop 32).take 32) = true := by decide +kernel
theorem row15_12_64 : run z1 ((O15_12.drop 64).take 32) = true := by decide +kernel
theorem row15_12_96 : run z1 ((O15_12.drop 96).take 32) = true := by decide +kernel
theorem row15_12_128 : run z1 ((O15_12.drop 128).take 32) = true := by decide +kernel
theorem row15_12_160 : run z1 ((O15_12.drop 160).take 32) = true := by decide +kernel
theorem row15_12_192 : run z1 ((O15_12.drop 192).take 32) = true := by decide +kernel
theorem row15_12_224 : run z1 (O15_12.drop 224) = true := by decide +kernel
theorem cert15_12 : run z1 O15_12 = true := firstRows (joined row15_12_0 (joined row15_12_32 (joined row15_12_64 (joined row15_12_96 (joined row15_12_128 (joined row15_12_160 (joined row15_12_192 row15_12_224)))))))
#print axioms cert15_12
theorem row15_13_0 : run z1 ((O15_13.drop 0).take 32) = true := by decide +kernel
theorem row15_13_32 : run z1 ((O15_13.drop 32).take 32) = true := by decide +kernel
theorem row15_13_64 : run z1 ((O15_13.drop 64).take 32) = true := by decide +kernel
theorem row15_13_96 : run z1 ((O15_13.drop 96).take 32) = true := by decide +kernel
theorem row15_13_128 : run z1 ((O15_13.drop 128).take 32) = true := by decide +kernel
theorem row15_13_160 : run z1 ((O15_13.drop 160).take 32) = true := by decide +kernel
theorem row15_13_192 : run z1 ((O15_13.drop 192).take 32) = true := by decide +kernel
theorem row15_13_224 : run z1 (O15_13.drop 224) = true := by decide +kernel
theorem cert15_13 : run z1 O15_13 = true := firstRows (joined row15_13_0 (joined row15_13_32 (joined row15_13_64 (joined row15_13_96 (joined row15_13_128 (joined row15_13_160 (joined row15_13_192 row15_13_224)))))))
#print axioms cert15_13
theorem row15_14_0 : run z1 ((O15_14.drop 0).take 32) = true := by decide +kernel
theorem row15_14_32 : run z1 ((O15_14.drop 32).take 32) = true := by decide +kernel
theorem row15_14_64 : run z1 ((O15_14.drop 64).take 32) = true := by decide +kernel
theorem row15_14_96 : run z1 ((O15_14.drop 96).take 32) = true := by decide +kernel
theorem row15_14_128 : run z1 ((O15_14.drop 128).take 32) = true := by decide +kernel
theorem row15_14_160 : run z1 ((O15_14.drop 160).take 32) = true := by decide +kernel
theorem row15_14_192 : run z1 ((O15_14.drop 192).take 32) = true := by decide +kernel
theorem row15_14_224 : run z1 (O15_14.drop 224) = true := by decide +kernel
theorem cert15_14 : run z1 O15_14 = true := firstRows (joined row15_14_0 (joined row15_14_32 (joined row15_14_64 (joined row15_14_96 (joined row15_14_128 (joined row15_14_160 (joined row15_14_192 row15_14_224)))))))
#print axioms cert15_14
theorem row15_15_0 : run z1 ((O15_15.drop 0).take 32) = true := by decide +kernel
theorem row15_15_32 : run z1 ((O15_15.drop 32).take 32) = true := by decide +kernel
theorem row15_15_64 : run z1 ((O15_15.drop 64).take 32) = true := by decide +kernel
theorem row15_15_96 : run z1 ((O15_15.drop 96).take 32) = true := by decide +kernel
theorem row15_15_128 : run z1 ((O15_15.drop 128).take 32) = true := by decide +kernel
theorem row15_15_160 : run z1 ((O15_15.drop 160).take 32) = true := by decide +kernel
theorem row15_15_192 : run z1 ((O15_15.drop 192).take 32) = true := by decide +kernel
theorem row15_15_224 : run z1 (O15_15.drop 224) = true := by decide +kernel
theorem cert15_15 : run z1 O15_15 = true := firstRows (joined row15_15_0 (joined row15_15_32 (joined row15_15_64 (joined row15_15_96 (joined row15_15_128 (joined row15_15_160 (joined row15_15_192 row15_15_224)))))))
#print axioms cert15_15

end Erdos939.C62
