import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq102 : run [8428892481, 8208541201, 7992538801, 7780827681] es = true := by decide +kernel
end SqLite
