import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq080 : run [1220703125, 874503125, 607753125, 407253125] es = true := by decide +kernel
end SqLite
