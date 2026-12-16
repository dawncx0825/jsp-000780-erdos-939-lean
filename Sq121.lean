import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq121 : run [519885601, 492884401, 466948881, 442050625] es = true := by decide +kernel
end SqLite
