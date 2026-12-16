import C62Coeff
import C62Odds
namespace Erdos939.C62
set_option maxRecDepth 130000
set_option maxHeartbeats 1000000000
theorem ex15 : (d15.flatMap expand == O15) = true := by decide +kernel
#print axioms ex15
end Erdos939.C62
