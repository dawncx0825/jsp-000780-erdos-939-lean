import C62Odds
import C62Z11
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row5_12_0 : run z11 ((O5_12.drop 0).take 32) = true := by decide +kernel
theorem row5_12_32 : run z11 ((O5_12.drop 32).take 32) = true := by decide +kernel
theorem row5_12_64 : run z11 ((O5_12.drop 64).take 32) = true := by decide +kernel
theorem row5_12_96 : run z11 ((O5_12.drop 96).take 32) = true := by decide +kernel
theorem row5_12_128 : run z11 ((O5_12.drop 128).take 32) = true := by decide +kernel
theorem row5_12_160 : run z11 ((O5_12.drop 160).take 32) = true := by decide +kernel
theorem row5_12_192 : run z11 ((O5_12.drop 192).take 32) = true := by decide +kernel
theorem row5_12_224 : run z11 (O5_12.drop 224) = true := by decide +kernel
theorem cert5_12 : run z11 O5_12 = true := firstRows (joined row5_12_0 (joined row5_12_32 (joined row5_12_64 (joined row5_12_96 (joined row5_12_128 (joined row5_12_160 (joined row5_12_192 row5_12_224)))))))
#print axioms cert5_12
theorem row5_13_0 : run z11 ((O5_13.drop 0).take 32) = true := by decide +kernel
theorem row5_13_32 : run z11 ((O5_13.drop 32).take 32) = true := by decide +kernel
theorem row5_13_64 : run z11 ((O5_13.drop 64).take 32) = true := by decide +kernel
theorem row5_13_96 : run z11 ((O5_13.drop 96).take 32) = true := by decide +kernel
theorem row5_13_128 : run z11 ((O5_13.drop 128).take 32) = true := by decide +kernel
theorem row5_13_160 : run z11 ((O5_13.drop 160).take 32) = true := by decide +kernel
theorem row5_13_192 : run z11 ((O5_13.drop 192).take 32) = true := by decide +kernel
theorem row5_13_224 : run z11 (O5_13.drop 224) = true := by decide +kernel
theorem cert5_13 : run z11 O5_13 = true := firstRows (joined row5_13_0 (joined row5_13_32 (joined row5_13_64 (joined row5_13_96 (joined row5_13_128 (joined row5_13_160 (joined row5_13_192 row5_13_224)))))))
#print axioms cert5_13
theorem row5_14_0 : run z11 ((O5_14.drop 0).take 32) = true := by decide +kernel
theorem row5_14_32 : run z11 ((O5_14.drop 32).take 32) = true := by decide +kernel
theorem row5_14_64 : run z11 ((O5_14.drop 64).take 32) = true := by decide +kernel
theorem row5_14_96 : run z11 ((O5_14.drop 96).take 32) = true := by decide +kernel
theorem row5_14_128 : run z11 ((O5_14.drop 128).take 32) = true := by decide +kernel
theorem row5_14_160 : run z11 ((O5_14.drop 160).take 32) = true := by decide +kernel
theorem row5_14_192 : run z11 ((O5_14.drop 192).take 32) = true := by decide +kernel
theorem row5_14_224 : run z11 (O5_14.drop 224) = true := by decide +kernel
theorem cert5_14 : run z11 O5_14 = true := firstRows (joined row5_14_0 (joined row5_14_32 (joined row5_14_64 (joined row5_14_96 (joined row5_14_128 (joined row5_14_160 (joined row5_14_192 row5_14_224)))))))
#print axioms cert5_14
theorem row5_15_0 : run z11 ((O5_15.drop 0).take 32) = true := by decide +kernel
theorem row5_15_32 : run z11 ((O5_15.drop 32).take 32) = true := by decide +kernel
theorem row5_15_64 : run z11 ((O5_15.drop 64).take 32) = true := by decide +kernel
theorem row5_15_96 : run z11 ((O5_15.drop 96).take 32) = true := by decide +kernel
theorem row5_15_128 : run z11 ((O5_15.drop 128).take 32) = true := by decide +kernel
theorem row5_15_160 : run z11 ((O5_15.drop 160).take 32) = true := by decide +kernel
theorem row5_15_192 : run z11 ((O5_15.drop 192).take 32) = true := by decide +kernel
theorem row5_15_224 : run z11 (O5_15.drop 224) = true := by decide +kernel
theorem cert5_15 : run z11 O5_15 = true := firstRows (joined row5_15_0 (joined row5_15_32 (joined row5_15_64 (joined row5_15_96 (joined row5_15_128 (joined row5_15_160 (joined row5_15_192 row5_15_224)))))))
#print axioms cert5_15

end Erdos939.C62
