import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq086 : run [5508110403, 4896722403, 4337701875, 3827969523] es = true := by decide +kernel
end SqLite
