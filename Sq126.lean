import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq126 : run [151807041, 141158161, 131079601, 121550625] es = true := by decide +kernel
end SqLite
