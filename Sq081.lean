import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq081 : run [261003125, 158203125, 89253125, 45753125] es = true := by decide +kernel
end SqLite
