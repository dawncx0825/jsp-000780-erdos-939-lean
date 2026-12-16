import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq018 : run [1162261467, 854296875, 612012267, 425329947] es = true := by decide +kernel
end SqLite
