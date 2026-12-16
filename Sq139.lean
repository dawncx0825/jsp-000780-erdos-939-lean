import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq139 : run [2401, 625, 81, 1] es = true := by decide +kernel
end SqLite
