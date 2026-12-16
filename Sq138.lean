import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq138 : run [50625, 28561, 14641, 6561] es = true := by decide +kernel
end SqLite
