import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq001 : run [13839609375, 170859375, 15247889631, 5082629877] es = true := by decide +kernel
end SqLite
