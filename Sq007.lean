import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq007 : run [12582109375, 1313046875, 11865234375, 1537734375] es = true := by decide +kernel
end SqLite
