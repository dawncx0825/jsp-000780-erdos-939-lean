import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq025 : run [3810716361, 47045881, 5865429267, 15085980625] es = true := by decide +kernel
end SqLite
