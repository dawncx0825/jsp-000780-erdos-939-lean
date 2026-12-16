import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq135 : run [2313441, 1874161, 1500625, 1185921] es = true := by decide +kernel
end SqLite
