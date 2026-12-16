import PureCheck780
namespace Erdos939.Pure
set_option maxHeartbeats 5000000 in
theorem ok : check = true := by decide +kernel
#print axioms ok
end Erdos939.Pure
