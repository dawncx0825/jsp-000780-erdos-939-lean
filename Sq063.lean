import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq063 : run [20511149, 15453659543, 4022714375, 521343783] es = true := by decide +kernel
end SqLite
