import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq038 : run [228765625, 102515625, 37515625, 9765625] es = true := by decide +kernel
end SqLite
