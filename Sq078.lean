import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq078 : run [8830503125, 7229503125, 5856753125, 4689453125] es = true := by decide +kernel
end SqLite
