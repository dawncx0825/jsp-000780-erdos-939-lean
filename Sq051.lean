import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq051 : run [1750329, 455625, 59049, 729] es = true := by decide +kernel
end SqLite
