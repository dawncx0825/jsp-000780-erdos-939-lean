import C62Odds
import C62Z1
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row15_8_0 : run z1 ((O15_8.drop 0).take 32) = true := by decide +kernel
theorem row15_8_32 : run z1 ((O15_8.drop 32).take 32) = true := by decide +kernel
theorem row15_8_64 : run z1 ((O15_8.drop 64).take 32) = true := by decide +kernel
theorem row15_8_96 : run z1 ((O15_8.drop 96).take 32) = true := by decide +kernel
theorem row15_8_128 : run z1 ((O15_8.drop 128).take 32) = true := by decide +kernel
theorem row15_8_160 : run z1 ((O15_8.drop 160).take 32) = true := by decide +kernel
theorem row15_8_192 : run z1 ((O15_8.drop 192).take 32) = true := by decide +kernel
theorem row15_8_224 : run z1 (O15_8.drop 224) = true := by decide +kernel
theorem cert15_8 : run z1 O15_8 = true := firstRows (joined row15_8_0 (joined row15_8_32 (joined row15_8_64 (joined row15_8_96 (joined row15_8_128 (joined row15_8_160 (joined row15_8_192 row15_8_224)))))))
#print axioms cert15_8
theorem row15_9_0 : run z1 ((O15_9.drop 0).take 32) = true := by decide +kernel
theorem row15_9_32 : run z1 ((O15_9.drop 32).take 32) = true := by decide +kernel
theorem row15_9_64 : run z1 ((O15_9.drop 64).take 32) = true := by decide +kernel
theorem row15_9_96 : run z1 ((O15_9.drop 96).take 32) = true := by decide +kernel
theorem row15_9_128 : run z1 ((O15_9.drop 128).take 32) = true := by decide +kernel
theorem row15_9_160 : run z1 ((O15_9.drop 160).take 32) = true := by decide +kernel
theorem row15_9_192 : run z1 ((O15_9.drop 192).take 32) = true := by decide +kernel
theorem row15_9_224 : run z1 (O15_9.drop 224) = true := by decide +kernel
theorem cert15_9 : run z1 O15_9 = true := firstRows (joined row15_9_0 (joined row15_9_32 (joined row15_9_64 (joined row15_9_96 (joined row15_9_128 (joined row15_9_160 (joined row15_9_192 row15_9_224)))))))
#print axioms cert15_9
theorem row15_10_0 : run z1 ((O15_10.drop 0).take 32) = true := by decide +kernel
theorem row15_10_32 : run z1 ((O15_10.drop 32).take 32) = true := by decide +kernel
theorem row15_10_64 : run z1 ((O15_10.drop 64).take 32) = true := by decide +kernel
theorem row15_10_96 : run z1 ((O15_10.drop 96).take 32) = true := by decide +kernel
theorem row15_10_128 : run z1 ((O15_10.drop 128).take 32) = true := by decide +kernel
theorem row15_10_160 : run z1 ((O15_10.drop 160).take 32) = true := by decide +kernel
theorem row15_10_192 : run z1 ((O15_10.drop 192).take 32) = true := by decide +kernel
theorem row15_10_224 : run z1 (O15_10.drop 224) = true := by decide +kernel
theorem cert15_10 : run z1 O15_10 = true := firstRows (joined row15_10_0 (joined row15_10_32 (joined row15_10_64 (joined row15_10_96 (joined row15_10_128 (joined row15_10_160 (joined row15_10_192 row15_10_224)))))))
#print axioms cert15_10
theorem row15_11_0 : run z1 ((O15_11.drop 0).take 32) = true := by decide +kernel
theorem row15_11_32 : run z1 ((O15_11.drop 32).take 32) = true := by decide +kernel
theorem row15_11_64 : run z1 ((O15_11.drop 64).take 32) = true := by decide +kernel
theorem row15_11_96 : run z1 ((O15_11.drop 96).take 32) = true := by decide +kernel
theorem row15_11_128 : run z1 ((O15_11.drop 128).take 32) = true := by decide +kernel
theorem row15_11_160 : run z1 ((O15_11.drop 160).take 32) = true := by decide +kernel
theorem row15_11_192 : run z1 ((O15_11.drop 192).take 32) = true := by decide +kernel
theorem row15_11_224 : run z1 (O15_11.drop 224) = true := by decide +kernel
theorem cert15_11 : run z1 O15_11 = true := firstRows (joined row15_11_0 (joined row15_11_32 (joined row15_11_64 (joined row15_11_96 (joined row15_11_128 (joined row15_11_160 (joined row15_11_192 row15_11_224)))))))
#print axioms cert15_11

end Erdos939.C62
