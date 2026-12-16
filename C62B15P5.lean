import C62Odds
import C62Z1
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row15_20_0 : run z1 ((O15_20.drop 0).take 32) = true := by decide +kernel
theorem row15_20_32 : run z1 ((O15_20.drop 32).take 32) = true := by decide +kernel
theorem row15_20_64 : run z1 ((O15_20.drop 64).take 32) = true := by decide +kernel
theorem row15_20_96 : run z1 ((O15_20.drop 96).take 32) = true := by decide +kernel
theorem row15_20_128 : run z1 ((O15_20.drop 128).take 32) = true := by decide +kernel
theorem row15_20_160 : run z1 ((O15_20.drop 160).take 32) = true := by decide +kernel
theorem row15_20_192 : run z1 ((O15_20.drop 192).take 32) = true := by decide +kernel
theorem row15_20_224 : run z1 (O15_20.drop 224) = true := by decide +kernel
theorem cert15_20 : run z1 O15_20 = true := firstRows (joined row15_20_0 (joined row15_20_32 (joined row15_20_64 (joined row15_20_96 (joined row15_20_128 (joined row15_20_160 (joined row15_20_192 row15_20_224)))))))
#print axioms cert15_20
theorem row15_21_0 : run z1 ((O15_21.drop 0).take 32) = true := by decide +kernel
theorem row15_21_32 : run z1 ((O15_21.drop 32).take 32) = true := by decide +kernel
theorem row15_21_64 : run z1 ((O15_21.drop 64).take 32) = true := by decide +kernel
theorem row15_21_96 : run z1 ((O15_21.drop 96).take 32) = true := by decide +kernel
theorem row15_21_128 : run z1 (O15_21.drop 128) = true := by decide +kernel
theorem cert15_21 : run z1 O15_21 = true := firstRows (joined row15_21_0 (joined row15_21_32 (joined row15_21_64 (joined row15_21_96 row15_21_128))))
#print axioms cert15_21

end Erdos939.C62
