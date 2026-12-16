import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq136 : run [923521, 707281, 531441, 390625] es = true := by decide +kernel
end SqLite
