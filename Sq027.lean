import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq027 : run [11390625, 15083778125, 1172914587, 11589168409] es = true := by decide +kernel
end SqLite
