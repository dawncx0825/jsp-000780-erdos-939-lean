import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq075 : run [1403737447, 850854375, 480024727, 246071287] es = true := by decide +kernel
end SqLite
