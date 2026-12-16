import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq077 : run [16807, 15249003125, 12814453125, 10683753125] es = true := by decide +kernel
end SqLite
