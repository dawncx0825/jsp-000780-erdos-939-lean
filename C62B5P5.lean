import C62Odds
import C62Z11
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row5_20_0 : run z11 ((O5_20.drop 0).take 32) = true := by decide +kernel
theorem row5_20_32 : run z11 ((O5_20.drop 32).take 32) = true := by decide +kernel
theorem row5_20_64 : run z11 ((O5_20.drop 64).take 32) = true := by decide +kernel
theorem row5_20_96 : run z11 ((O5_20.drop 96).take 32) = true := by decide +kernel
theorem row5_20_128 : run z11 ((O5_20.drop 128).take 32) = true := by decide +kernel
theorem row5_20_160 : run z11 ((O5_20.drop 160).take 32) = true := by decide +kernel
theorem row5_20_192 : run z11 ((O5_20.drop 192).take 32) = true := by decide +kernel
theorem row5_20_224 : run z11 (O5_20.drop 224) = true := by decide +kernel
theorem cert5_20 : run z11 O5_20 = true := firstRows (joined row5_20_0 (joined row5_20_32 (joined row5_20_64 (joined row5_20_96 (joined row5_20_128 (joined row5_20_160 (joined row5_20_192 row5_20_224)))))))
#print axioms cert5_20
theorem row5_21_0 : run z11 ((O5_21.drop 0).take 32) = true := by decide +kernel
theorem row5_21_32 : run z11 ((O5_21.drop 32).take 32) = true := by decide +kernel
theorem row5_21_64 : run z11 ((O5_21.drop 64).take 32) = true := by decide +kernel
theorem row5_21_96 : run z11 ((O5_21.drop 96).take 32) = true := by decide +kernel
theorem row5_21_128 : run z11 ((O5_21.drop 128).take 32) = true := by decide +kernel
theorem row5_21_160 : run z11 ((O5_21.drop 160).take 32) = true := by decide +kernel
theorem row5_21_192 : run z11 ((O5_21.drop 192).take 32) = true := by decide +kernel
theorem row5_21_224 : run z11 (O5_21.drop 224) = true := by decide +kernel
theorem cert5_21 : run z11 O5_21 = true := firstRows (joined row5_21_0 (joined row5_21_32 (joined row5_21_64 (joined row5_21_96 (joined row5_21_128 (joined row5_21_160 (joined row5_21_192 row5_21_224)))))))
#print axioms cert5_21
theorem row5_22_0 : run z11 ((O5_22.drop 0).take 32) = true := by decide +kernel
theorem row5_22_32 : run z11 ((O5_22.drop 32).take 32) = true := by decide +kernel
theorem row5_22_64 : run z11 ((O5_22.drop 64).take 32) = true := by decide +kernel
theorem row5_22_96 : run z11 ((O5_22.drop 96).take 32) = true := by decide +kernel
theorem row5_22_128 : run z11 ((O5_22.drop 128).take 32) = true := by decide +kernel
theorem row5_22_160 : run z11 ((O5_22.drop 160).take 32) = true := by decide +kernel
theorem row5_22_192 : run z11 ((O5_22.drop 192).take 32) = true := by decide +kernel
theorem row5_22_224 : run z11 (O5_22.drop 224) = true := by decide +kernel
theorem cert5_22 : run z11 O5_22 = true := firstRows (joined row5_22_0 (joined row5_22_32 (joined row5_22_64 (joined row5_22_96 (joined row5_22_128 (joined row5_22_160 (joined row5_22_192 row5_22_224)))))))
#print axioms cert5_22
theorem row5_23_0 : run z11 ((O5_23.drop 0).take 32) = true := by decide +kernel
theorem row5_23_32 : run z11 ((O5_23.drop 32).take 32) = true := by decide +kernel
theorem row5_23_64 : run z11 ((O5_23.drop 64).take 32) = true := by decide +kernel
theorem row5_23_96 : run z11 ((O5_23.drop 96).take 32) = true := by decide +kernel
theorem row5_23_128 : run z11 ((O5_23.drop 128).take 32) = true := by decide +kernel
theorem row5_23_160 : run z11 ((O5_23.drop 160).take 32) = true := by decide +kernel
theorem row5_23_192 : run z11 ((O5_23.drop 192).take 32) = true := by decide +kernel
theorem row5_23_224 : run z11 (O5_23.drop 224) = true := by decide +kernel
theorem cert5_23 : run z11 O5_23 = true := firstRows (joined row5_23_0 (joined row5_23_32 (joined row5_23_64 (joined row5_23_96 (joined row5_23_128 (joined row5_23_160 (joined row5_23_192 row5_23_224)))))))
#print axioms cert5_23

end Erdos939.C62
