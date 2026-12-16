import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq010 : run [187578125, 48828125, 6328125, 78125] es = true := by decide +kernel
end SqLite
