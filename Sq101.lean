import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq101 : run [9354951841, 9116621361, 8882874001, 8653650625] es = true := by decide +kernel
end SqLite
