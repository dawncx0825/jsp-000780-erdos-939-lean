import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq120 : run [639128961, 607573201, 577200625, 547981281] es = true := by decide +kernel
end SqLite
