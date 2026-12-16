import C62Odds
import C62Z11
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row5_28_0 : run z11 ((O5_28.drop 0).take 32) = true := by decide +kernel
theorem row5_28_32 : run z11 ((O5_28.drop 32).take 32) = true := by decide +kernel
theorem row5_28_64 : run z11 ((O5_28.drop 64).take 32) = true := by decide +kernel
theorem row5_28_96 : run z11 ((O5_28.drop 96).take 32) = true := by decide +kernel
theorem row5_28_128 : run z11 ((O5_28.drop 128).take 32) = true := by decide +kernel
theorem row5_28_160 : run z11 ((O5_28.drop 160).take 32) = true := by decide +kernel
theorem row5_28_192 : run z11 ((O5_28.drop 192).take 32) = true := by decide +kernel
theorem row5_28_224 : run z11 (O5_28.drop 224) = true := by decide +kernel
theorem cert5_28 : run z11 O5_28 = true := firstRows (joined row5_28_0 (joined row5_28_32 (joined row5_28_64 (joined row5_28_96 (joined row5_28_128 (joined row5_28_160 (joined row5_28_192 row5_28_224)))))))
#print axioms cert5_28
theorem row5_29_0 : run z11 ((O5_29.drop 0).take 32) = true := by decide +kernel
theorem row5_29_32 : run z11 ((O5_29.drop 32).take 32) = true := by decide +kernel
theorem row5_29_64 : run z11 ((O5_29.drop 64).take 32) = true := by decide +kernel
theorem row5_29_96 : run z11 ((O5_29.drop 96).take 32) = true := by decide +kernel
theorem row5_29_128 : run z11 ((O5_29.drop 128).take 32) = true := by decide +kernel
theorem row5_29_160 : run z11 ((O5_29.drop 160).take 32) = true := by decide +kernel
theorem row5_29_192 : run z11 ((O5_29.drop 192).take 32) = true := by decide +kernel
theorem row5_29_224 : run z11 (O5_29.drop 224) = true := by decide +kernel
theorem cert5_29 : run z11 O5_29 = true := firstRows (joined row5_29_0 (joined row5_29_32 (joined row5_29_64 (joined row5_29_96 (joined row5_29_128 (joined row5_29_160 (joined row5_29_192 row5_29_224)))))))
#print axioms cert5_29
theorem row5_30_0 : run z11 ((O5_30.drop 0).take 32) = true := by decide +kernel
theorem row5_30_32 : run z11 ((O5_30.drop 32).take 32) = true := by decide +kernel
theorem row5_30_64 : run z11 ((O5_30.drop 64).take 32) = true := by decide +kernel
theorem row5_30_96 : run z11 ((O5_30.drop 96).take 32) = true := by decide +kernel
theorem row5_30_128 : run z11 ((O5_30.drop 128).take 32) = true := by decide +kernel
theorem row5_30_160 : run z11 ((O5_30.drop 160).take 32) = true := by decide +kernel
theorem row5_30_192 : run z11 ((O5_30.drop 192).take 32) = true := by decide +kernel
theorem row5_30_224 : run z11 (O5_30.drop 224) = true := by decide +kernel
theorem cert5_30 : run z11 O5_30 = true := firstRows (joined row5_30_0 (joined row5_30_32 (joined row5_30_64 (joined row5_30_96 (joined row5_30_128 (joined row5_30_160 (joined row5_30_192 row5_30_224)))))))
#print axioms cert5_30
theorem row5_31_0 : run z11 ((O5_31.drop 0).take 32) = true := by decide +kernel
theorem row5_31_32 : run z11 ((O5_31.drop 32).take 32) = true := by decide +kernel
theorem row5_31_64 : run z11 ((O5_31.drop 64).take 32) = true := by decide +kernel
theorem row5_31_96 : run z11 ((O5_31.drop 96).take 32) = true := by decide +kernel
theorem row5_31_128 : run z11 ((O5_31.drop 128).take 32) = true := by decide +kernel
theorem row5_31_160 : run z11 ((O5_31.drop 160).take 32) = true := by decide +kernel
theorem row5_31_192 : run z11 ((O5_31.drop 192).take 32) = true := by decide +kernel
theorem row5_31_224 : run z11 (O5_31.drop 224) = true := by decide +kernel
theorem cert5_31 : run z11 O5_31 = true := firstRows (joined row5_31_0 (joined row5_31_32 (joined row5_31_64 (joined row5_31_96 (joined row5_31_128 (joined row5_31_160 (joined row5_31_192 row5_31_224)))))))
#print axioms cert5_31

end Erdos939.C62
