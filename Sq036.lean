import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq036 : run [8303765625, 6103515625, 4372515625, 3038765625] es = true := by decide +kernel
end SqLite
