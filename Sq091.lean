import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq091 : run [171869283, 129140163, 94921875, 68001363] es = true := by decide +kernel
end SqLite
