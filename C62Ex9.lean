import C62Coeff
import C62Odds
namespace Erdos939.C62
set_option maxRecDepth 130000
set_option maxHeartbeats 1000000000
theorem ex9 : (d9.flatMap expand == O9) = true := by decide +kernel
#print axioms ex9
end Erdos939.C62
