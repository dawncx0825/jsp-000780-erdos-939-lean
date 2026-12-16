import C62Odds
import C62Z11
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row5_8_0 : run z11 ((O5_8.drop 0).take 32) = true := by decide +kernel
theorem row5_8_32 : run z11 ((O5_8.drop 32).take 32) = true := by decide +kernel
theorem row5_8_64 : run z11 ((O5_8.drop 64).take 32) = true := by decide +kernel
theorem row5_8_96 : run z11 ((O5_8.drop 96).take 32) = true := by decide +kernel
theorem row5_8_128 : run z11 ((O5_8.drop 128).take 32) = true := by decide +kernel
theorem row5_8_160 : run z11 ((O5_8.drop 160).take 32) = true := by decide +kernel
theorem row5_8_192 : run z11 ((O5_8.drop 192).take 32) = true := by decide +kernel
theorem row5_8_224 : run z11 (O5_8.drop 224) = true := by decide +kernel
theorem cert5_8 : run z11 O5_8 = true := firstRows (joined row5_8_0 (joined row5_8_32 (joined row5_8_64 (joined row5_8_96 (joined row5_8_128 (joined row5_8_160 (joined row5_8_192 row5_8_224)))))))
#print axioms cert5_8
theorem row5_9_0 : run z11 ((O5_9.drop 0).take 32) = true := by decide +kernel
theorem row5_9_32 : run z11 ((O5_9.drop 32).take 32) = true := by decide +kernel
theorem row5_9_64 : run z11 ((O5_9.drop 64).take 32) = true := by decide +kernel
theorem row5_9_96 : run z11 ((O5_9.drop 96).take 32) = true := by decide +kernel
theorem row5_9_128 : run z11 ((O5_9.drop 128).take 32) = true := by decide +kernel
theorem row5_9_160 : run z11 ((O5_9.drop 160).take 32) = true := by decide +kernel
theorem row5_9_192 : run z11 ((O5_9.drop 192).take 32) = true := by decide +kernel
theorem row5_9_224 : run z11 (O5_9.drop 224) = true := by decide +kernel
theorem cert5_9 : run z11 O5_9 = true := firstRows (joined row5_9_0 (joined row5_9_32 (joined row5_9_64 (joined row5_9_96 (joined row5_9_128 (joined row5_9_160 (joined row5_9_192 row5_9_224)))))))
#print axioms cert5_9
theorem row5_10_0 : run z11 ((O5_10.drop 0).take 32) = true := by decide +kernel
theorem row5_10_32 : run z11 ((O5_10.drop 32).take 32) = true := by decide +kernel
theorem row5_10_64 : run z11 ((O5_10.drop 64).take 32) = true := by decide +kernel
theorem row5_10_96 : run z11 ((O5_10.drop 96).take 32) = true := by decide +kernel
theorem row5_10_128 : run z11 ((O5_10.drop 128).take 32) = true := by decide +kernel
theorem row5_10_160 : run z11 ((O5_10.drop 160).take 32) = true := by decide +kernel
theorem row5_10_192 : run z11 ((O5_10.drop 192).take 32) = true := by decide +kernel
theorem row5_10_224 : run z11 (O5_10.drop 224) = true := by decide +kernel
theorem cert5_10 : run z11 O5_10 = true := firstRows (joined row5_10_0 (joined row5_10_32 (joined row5_10_64 (joined row5_10_96 (joined row5_10_128 (joined row5_10_160 (joined row5_10_192 row5_10_224)))))))
#print axioms cert5_10
theorem row5_11_0 : run z11 ((O5_11.drop 0).take 32) = true := by decide +kernel
theorem row5_11_32 : run z11 ((O5_11.drop 32).take 32) = true := by decide +kernel
theorem row5_11_64 : run z11 ((O5_11.drop 64).take 32) = true := by decide +kernel
theorem row5_11_96 : run z11 ((O5_11.drop 96).take 32) = true := by decide +kernel
theorem row5_11_128 : run z11 ((O5_11.drop 128).take 32) = true := by decide +kernel
theorem row5_11_160 : run z11 ((O5_11.drop 160).take 32) = true := by decide +kernel
theorem row5_11_192 : run z11 ((O5_11.drop 192).take 32) = true := by decide +kernel
theorem row5_11_224 : run z11 (O5_11.drop 224) = true := by decide +kernel
theorem cert5_11 : run z11 O5_11 = true := firstRows (joined row5_11_0 (joined row5_11_32 (joined row5_11_64 (joined row5_11_96 (joined row5_11_128 (joined row5_11_160 (joined row5_11_192 row5_11_224)))))))
#print axioms cert5_11

end Erdos939.C62
