import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq074 : run [6565234375, 4703287687, 3268642167, 2190305047] es = true := by decide +kernel
end SqLite
