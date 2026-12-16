import C62Odds
import C62Z11
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row5_24_0 : run z11 ((O5_24.drop 0).take 32) = true := by decide +kernel
theorem row5_24_32 : run z11 ((O5_24.drop 32).take 32) = true := by decide +kernel
theorem row5_24_64 : run z11 ((O5_24.drop 64).take 32) = true := by decide +kernel
theorem row5_24_96 : run z11 ((O5_24.drop 96).take 32) = true := by decide +kernel
theorem row5_24_128 : run z11 ((O5_24.drop 128).take 32) = true := by decide +kernel
theorem row5_24_160 : run z11 ((O5_24.drop 160).take 32) = true := by decide +kernel
theorem row5_24_192 : run z11 ((O5_24.drop 192).take 32) = true := by decide +kernel
theorem row5_24_224 : run z11 (O5_24.drop 224) = true := by decide +kernel
theorem cert5_24 : run z11 O5_24 = true := firstRows (joined row5_24_0 (joined row5_24_32 (joined row5_24_64 (joined row5_24_96 (joined row5_24_128 (joined row5_24_160 (joined row5_24_192 row5_24_224)))))))
#print axioms cert5_24
theorem row5_25_0 : run z11 ((O5_25.drop 0).take 32) = true := by decide +kernel
theorem row5_25_32 : run z11 ((O5_25.drop 32).take 32) = true := by decide +kernel
theorem row5_25_64 : run z11 ((O5_25.drop 64).take 32) = true := by decide +kernel
theorem row5_25_96 : run z11 ((O5_25.drop 96).take 32) = true := by decide +kernel
theorem row5_25_128 : run z11 ((O5_25.drop 128).take 32) = true := by decide +kernel
theorem row5_25_160 : run z11 ((O5_25.drop 160).take 32) = true := by decide +kernel
theorem row5_25_192 : run z11 ((O5_25.drop 192).take 32) = true := by decide +kernel
theorem row5_25_224 : run z11 (O5_25.drop 224) = true := by decide +kernel
theorem cert5_25 : run z11 O5_25 = true := firstRows (joined row5_25_0 (joined row5_25_32 (joined row5_25_64 (joined row5_25_96 (joined row5_25_128 (joined row5_25_160 (joined row5_25_192 row5_25_224)))))))
#print axioms cert5_25
theorem row5_26_0 : run z11 ((O5_26.drop 0).take 32) = true := by decide +kernel
theorem row5_26_32 : run z11 ((O5_26.drop 32).take 32) = true := by decide +kernel
theorem row5_26_64 : run z11 ((O5_26.drop 64).take 32) = true := by decide +kernel
theorem row5_26_96 : run z11 ((O5_26.drop 96).take 32) = true := by decide +kernel
theorem row5_26_128 : run z11 ((O5_26.drop 128).take 32) = true := by decide +kernel
theorem row5_26_160 : run z11 ((O5_26.drop 160).take 32) = true := by decide +kernel
theorem row5_26_192 : run z11 ((O5_26.drop 192).take 32) = true := by decide +kernel
theorem row5_26_224 : run z11 (O5_26.drop 224) = true := by decide +kernel
theorem cert5_26 : run z11 O5_26 = true := firstRows (joined row5_26_0 (joined row5_26_32 (joined row5_26_64 (joined row5_26_96 (joined row5_26_128 (joined row5_26_160 (joined row5_26_192 row5_26_224)))))))
#print axioms cert5_26
theorem row5_27_0 : run z11 ((O5_27.drop 0).take 32) = true := by decide +kernel
theorem row5_27_32 : run z11 ((O5_27.drop 32).take 32) = true := by decide +kernel
theorem row5_27_64 : run z11 ((O5_27.drop 64).take 32) = true := by decide +kernel
theorem row5_27_96 : run z11 ((O5_27.drop 96).take 32) = true := by decide +kernel
theorem row5_27_128 : run z11 ((O5_27.drop 128).take 32) = true := by decide +kernel
theorem row5_27_160 : run z11 ((O5_27.drop 160).take 32) = true := by decide +kernel
theorem row5_27_192 : run z11 ((O5_27.drop 192).take 32) = true := by decide +kernel
theorem row5_27_224 : run z11 (O5_27.drop 224) = true := by decide +kernel
theorem cert5_27 : run z11 O5_27 = true := firstRows (joined row5_27_0 (joined row5_27_32 (joined row5_27_64 (joined row5_27_96 (joined row5_27_128 (joined row5_27_160 (joined row5_27_192 row5_27_224)))))))
#print axioms cert5_27

end Erdos939.C62
