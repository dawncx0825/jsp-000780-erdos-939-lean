import C62Odds
import C62Z11
namespace Erdos939.C62
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
theorem row5_32_0 : run z11 (O5_32.drop 0) = true := by decide +kernel
theorem cert5_32 : run z11 O5_32 = true := firstRows row5_32_0
#print axioms cert5_32

end Erdos939.C62
