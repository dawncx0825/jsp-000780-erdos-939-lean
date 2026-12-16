import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq132 : run [15752961, 13845841, 12117361, 10556001] es = true := by decide +kernel
end SqLite
