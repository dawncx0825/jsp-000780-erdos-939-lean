import C62Coeff
import C62Odds
namespace Erdos939.C62
set_option maxRecDepth 130000
set_option maxHeartbeats 1000000000
theorem ex13 : (d13.flatMap expand == O13) = true := by decide +kernel
#print axioms ex13
end Erdos939.C62
