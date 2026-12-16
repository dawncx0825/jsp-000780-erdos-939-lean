import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq134 : run [4879681, 4100625, 3418801, 2825761] es = true := by decide +kernel
end SqLite
