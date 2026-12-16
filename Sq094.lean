import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq094 : run [151875, 19683, 243, 16983563041] es = true := by decide +kernel
end SqLite
