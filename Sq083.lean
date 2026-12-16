import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq083 : run [3125, 16663715523, 15246364563, 13921411923] es = true := by decide +kernel
end SqLite
