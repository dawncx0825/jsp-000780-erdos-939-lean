import C62Odds
import C62Z11
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row5_4_0 : run z11 ((O5_4.drop 0).take 32) = true := by decide +kernel
theorem row5_4_32 : run z11 ((O5_4.drop 32).take 32) = true := by decide +kernel
theorem row5_4_64 : run z11 ((O5_4.drop 64).take 32) = true := by decide +kernel
theorem row5_4_96 : run z11 ((O5_4.drop 96).take 32) = true := by decide +kernel
theorem row5_4_128 : run z11 ((O5_4.drop 128).take 32) = true := by decide +kernel
theorem row5_4_160 : run z11 ((O5_4.drop 160).take 32) = true := by decide +kernel
theorem row5_4_192 : run z11 ((O5_4.drop 192).take 32) = true := by decide +kernel
theorem row5_4_224 : run z11 (O5_4.drop 224) = true := by decide +kernel
theorem cert5_4 : run z11 O5_4 = true := firstRows (joined row5_4_0 (joined row5_4_32 (joined row5_4_64 (joined row5_4_96 (joined row5_4_128 (joined row5_4_160 (joined row5_4_192 row5_4_224)))))))
#print axioms cert5_4
theorem row5_5_0 : run z11 ((O5_5.drop 0).take 32) = true := by decide +kernel
theorem row5_5_32 : run z11 ((O5_5.drop 32).take 32) = true := by decide +kernel
theorem row5_5_64 : run z11 ((O5_5.drop 64).take 32) = true := by decide +kernel
theorem row5_5_96 : run z11 ((O5_5.drop 96).take 32) = true := by decide +kernel
theorem row5_5_128 : run z11 ((O5_5.drop 128).take 32) = true := by decide +kernel
theorem row5_5_160 : run z11 ((O5_5.drop 160).take 32) = true := by decide +kernel
theorem row5_5_192 : run z11 ((O5_5.drop 192).take 32) = true := by decide +kernel
theorem row5_5_224 : run z11 (O5_5.drop 224) = true := by decide +kernel
theorem cert5_5 : run z11 O5_5 = true := firstRows (joined row5_5_0 (joined row5_5_32 (joined row5_5_64 (joined row5_5_96 (joined row5_5_128 (joined row5_5_160 (joined row5_5_192 row5_5_224)))))))
#print axioms cert5_5
theorem row5_6_0 : run z11 ((O5_6.drop 0).take 32) = true := by decide +kernel
theorem row5_6_32 : run z11 ((O5_6.drop 32).take 32) = true := by decide +kernel
theorem row5_6_64 : run z11 ((O5_6.drop 64).take 32) = true := by decide +kernel
theorem row5_6_96 : run z11 ((O5_6.drop 96).take 32) = true := by decide +kernel
theorem row5_6_128 : run z11 ((O5_6.drop 128).take 32) = true := by decide +kernel
theorem row5_6_160 : run z11 ((O5_6.drop 160).take 32) = true := by decide +kernel
theorem row5_6_192 : run z11 ((O5_6.drop 192).take 32) = true := by decide +kernel
theorem row5_6_224 : run z11 (O5_6.drop 224) = true := by decide +kernel
theorem cert5_6 : run z11 O5_6 = true := firstRows (joined row5_6_0 (joined row5_6_32 (joined row5_6_64 (joined row5_6_96 (joined row5_6_128 (joined row5_6_160 (joined row5_6_192 row5_6_224)))))))
#print axioms cert5_6
theorem row5_7_0 : run z11 ((O5_7.drop 0).take 32) = true := by decide +kernel
theorem row5_7_32 : run z11 ((O5_7.drop 32).take 32) = true := by decide +kernel
theorem row5_7_64 : run z11 ((O5_7.drop 64).take 32) = true := by decide +kernel
theorem row5_7_96 : run z11 ((O5_7.drop 96).take 32) = true := by decide +kernel
theorem row5_7_128 : run z11 ((O5_7.drop 128).take 32) = true := by decide +kernel
theorem row5_7_160 : run z11 ((O5_7.drop 160).take 32) = true := by decide +kernel
theorem row5_7_192 : run z11 ((O5_7.drop 192).take 32) = true := by decide +kernel
theorem row5_7_224 : run z11 (O5_7.drop 224) = true := by decide +kernel
theorem cert5_7 : run z11 O5_7 = true := firstRows (joined row5_7_0 (joined row5_7_32 (joined row5_7_64 (joined row5_7_96 (joined row5_7_128 (joined row5_7_160 (joined row5_7_192 row5_7_224)))))))
#print axioms cert5_7

end Erdos939.C62
