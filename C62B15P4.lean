import C62Odds
import C62Z1
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row15_16_0 : run z1 ((O15_16.drop 0).take 32) = true := by decide +kernel
theorem row15_16_32 : run z1 ((O15_16.drop 32).take 32) = true := by decide +kernel
theorem row15_16_64 : run z1 ((O15_16.drop 64).take 32) = true := by decide +kernel
theorem row15_16_96 : run z1 ((O15_16.drop 96).take 32) = true := by decide +kernel
theorem row15_16_128 : run z1 ((O15_16.drop 128).take 32) = true := by decide +kernel
theorem row15_16_160 : run z1 ((O15_16.drop 160).take 32) = true := by decide +kernel
theorem row15_16_192 : run z1 ((O15_16.drop 192).take 32) = true := by decide +kernel
theorem row15_16_224 : run z1 (O15_16.drop 224) = true := by decide +kernel
theorem cert15_16 : run z1 O15_16 = true := firstRows (joined row15_16_0 (joined row15_16_32 (joined row15_16_64 (joined row15_16_96 (joined row15_16_128 (joined row15_16_160 (joined row15_16_192 row15_16_224)))))))
#print axioms cert15_16
theorem row15_17_0 : run z1 ((O15_17.drop 0).take 32) = true := by decide +kernel
theorem row15_17_32 : run z1 ((O15_17.drop 32).take 32) = true := by decide +kernel
theorem row15_17_64 : run z1 ((O15_17.drop 64).take 32) = true := by decide +kernel
theorem row15_17_96 : run z1 ((O15_17.drop 96).take 32) = true := by decide +kernel
theorem row15_17_128 : run z1 ((O15_17.drop 128).take 32) = true := by decide +kernel
theorem row15_17_160 : run z1 ((O15_17.drop 160).take 32) = true := by decide +kernel
theorem row15_17_192 : run z1 ((O15_17.drop 192).take 32) = true := by decide +kernel
theorem row15_17_224 : run z1 (O15_17.drop 224) = true := by decide +kernel
theorem cert15_17 : run z1 O15_17 = true := firstRows (joined row15_17_0 (joined row15_17_32 (joined row15_17_64 (joined row15_17_96 (joined row15_17_128 (joined row15_17_160 (joined row15_17_192 row15_17_224)))))))
#print axioms cert15_17
theorem row15_18_0 : run z1 ((O15_18.drop 0).take 32) = true := by decide +kernel
theorem row15_18_32 : run z1 ((O15_18.drop 32).take 32) = true := by decide +kernel
theorem row15_18_64 : run z1 ((O15_18.drop 64).take 32) = true := by decide +kernel
theorem row15_18_96 : run z1 ((O15_18.drop 96).take 32) = true := by decide +kernel
theorem row15_18_128 : run z1 ((O15_18.drop 128).take 32) = true := by decide +kernel
theorem row15_18_160 : run z1 ((O15_18.drop 160).take 32) = true := by decide +kernel
theorem row15_18_192 : run z1 ((O15_18.drop 192).take 32) = true := by decide +kernel
theorem row15_18_224 : run z1 (O15_18.drop 224) = true := by decide +kernel
theorem cert15_18 : run z1 O15_18 = true := firstRows (joined row15_18_0 (joined row15_18_32 (joined row15_18_64 (joined row15_18_96 (joined row15_18_128 (joined row15_18_160 (joined row15_18_192 row15_18_224)))))))
#print axioms cert15_18
theorem row15_19_0 : run z1 ((O15_19.drop 0).take 32) = true := by decide +kernel
theorem row15_19_32 : run z1 ((O15_19.drop 32).take 32) = true := by decide +kernel
theorem row15_19_64 : run z1 ((O15_19.drop 64).take 32) = true := by decide +kernel
theorem row15_19_96 : run z1 ((O15_19.drop 96).take 32) = true := by decide +kernel
theorem row15_19_128 : run z1 ((O15_19.drop 128).take 32) = true := by decide +kernel
theorem row15_19_160 : run z1 ((O15_19.drop 160).take 32) = true := by decide +kernel
theorem row15_19_192 : run z1 ((O15_19.drop 192).take 32) = true := by decide +kernel
theorem row15_19_224 : run z1 (O15_19.drop 224) = true := by decide +kernel
theorem cert15_19 : run z1 O15_19 = true := firstRows (joined row15_19_0 (joined row15_19_32 (joined row15_19_64 (joined row15_19_96 (joined row15_19_128 (joined row15_19_160 (joined row15_19_192 row15_19_224)))))))
#print axioms cert15_19

end Erdos939.C62
