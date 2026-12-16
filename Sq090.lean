import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq090 : run [455421123, 364651875, 288178803, 224415603] es = true := by decide +kernel
end SqLite
