import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq008 : run [18984375, 15193828125, 10181328125, 6525078125] es = true := by decide +kernel
end SqLite
