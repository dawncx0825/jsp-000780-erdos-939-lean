import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq033 : run [73530625, 9529569, 117649, 5801453125] es = true := by decide +kernel
end SqLite
