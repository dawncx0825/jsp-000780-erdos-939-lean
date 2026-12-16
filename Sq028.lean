import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq028 : run [3016755625, 390971529, 4826809, 5536128125] es = true := by decide +kernel
end SqLite
