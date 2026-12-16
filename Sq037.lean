import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq037 : run [2036265625, 1305015625, 791015625, 446265625] es = true := by decide +kernel
end SqLite
