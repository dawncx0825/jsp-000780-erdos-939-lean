import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq034 : run [2516421875, 262609375, 9116296875, 2373046875] es = true := by decide +kernel
end SqLite
