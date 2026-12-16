import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq131 : run [25411681, 22667121, 20151121, 17850625] es = true := by decide +kernel
end SqLite
