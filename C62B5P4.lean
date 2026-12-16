import C62Odds
import C62Z11
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row5_16_0 : run z11 ((O5_16.drop 0).take 32) = true := by decide +kernel
theorem row5_16_32 : run z11 ((O5_16.drop 32).take 32) = true := by decide +kernel
theorem row5_16_64 : run z11 ((O5_16.drop 64).take 32) = true := by decide +kernel
theorem row5_16_96 : run z11 ((O5_16.drop 96).take 32) = true := by decide +kernel
theorem row5_16_128 : run z11 ((O5_16.drop 128).take 32) = true := by decide +kernel
theorem row5_16_160 : run z11 ((O5_16.drop 160).take 32) = true := by decide +kernel
theorem row5_16_192 : run z11 ((O5_16.drop 192).take 32) = true := by decide +kernel
theorem row5_16_224 : run z11 (O5_16.drop 224) = true := by decide +kernel
theorem cert5_16 : run z11 O5_16 = true := firstRows (joined row5_16_0 (joined row5_16_32 (joined row5_16_64 (joined row5_16_96 (joined row5_16_128 (joined row5_16_160 (joined row5_16_192 row5_16_224)))))))
#print axioms cert5_16
theorem row5_17_0 : run z11 ((O5_17.drop 0).take 32) = true := by decide +kernel
theorem row5_17_32 : run z11 ((O5_17.drop 32).take 32) = true := by decide +kernel
theorem row5_17_64 : run z11 ((O5_17.drop 64).take 32) = true := by decide +kernel
theorem row5_17_96 : run z11 ((O5_17.drop 96).take 32) = true := by decide +kernel
theorem row5_17_128 : run z11 ((O5_17.drop 128).take 32) = true := by decide +kernel
theorem row5_17_160 : run z11 ((O5_17.drop 160).take 32) = true := by decide +kernel
theorem row5_17_192 : run z11 ((O5_17.drop 192).take 32) = true := by decide +kernel
theorem row5_17_224 : run z11 (O5_17.drop 224) = true := by decide +kernel
theorem cert5_17 : run z11 O5_17 = true := firstRows (joined row5_17_0 (joined row5_17_32 (joined row5_17_64 (joined row5_17_96 (joined row5_17_128 (joined row5_17_160 (joined row5_17_192 row5_17_224)))))))
#print axioms cert5_17
theorem row5_18_0 : run z11 ((O5_18.drop 0).take 32) = true := by decide +kernel
theorem row5_18_32 : run z11 ((O5_18.drop 32).take 32) = true := by decide +kernel
theorem row5_18_64 : run z11 ((O5_18.drop 64).take 32) = true := by decide +kernel
theorem row5_18_96 : run z11 ((O5_18.drop 96).take 32) = true := by decide +kernel
theorem row5_18_128 : run z11 ((O5_18.drop 128).take 32) = true := by decide +kernel
theorem row5_18_160 : run z11 ((O5_18.drop 160).take 32) = true := by decide +kernel
theorem row5_18_192 : run z11 ((O5_18.drop 192).take 32) = true := by decide +kernel
theorem row5_18_224 : run z11 (O5_18.drop 224) = true := by decide +kernel
theorem cert5_18 : run z11 O5_18 = true := firstRows (joined row5_18_0 (joined row5_18_32 (joined row5_18_64 (joined row5_18_96 (joined row5_18_128 (joined row5_18_160 (joined row5_18_192 row5_18_224)))))))
#print axioms cert5_18
theorem row5_19_0 : run z11 ((O5_19.drop 0).take 32) = true := by decide +kernel
theorem row5_19_32 : run z11 ((O5_19.drop 32).take 32) = true := by decide +kernel
theorem row5_19_64 : run z11 ((O5_19.drop 64).take 32) = true := by decide +kernel
theorem row5_19_96 : run z11 ((O5_19.drop 96).take 32) = true := by decide +kernel
theorem row5_19_128 : run z11 ((O5_19.drop 128).take 32) = true := by decide +kernel
theorem row5_19_160 : run z11 ((O5_19.drop 160).take 32) = true := by decide +kernel
theorem row5_19_192 : run z11 ((O5_19.drop 192).take 32) = true := by decide +kernel
theorem row5_19_224 : run z11 (O5_19.drop 224) = true := by decide +kernel
theorem cert5_19 : run z11 O5_19 = true := firstRows (joined row5_19_0 (joined row5_19_32 (joined row5_19_64 (joined row5_19_96 (joined row5_19_128 (joined row5_19_160 (joined row5_19_192 row5_19_224)))))))
#print axioms cert5_19

end Erdos939.C62
