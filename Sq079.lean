import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq079 : run [3706003125, 2886003125, 2210253125, 1660753125] es = true := by decide +kernel
end SqLite
