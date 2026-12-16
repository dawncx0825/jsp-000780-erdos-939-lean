import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq030 : run [143496441, 1771561, 367653125, 2315685267] es = true := by decide +kernel
end SqLite
