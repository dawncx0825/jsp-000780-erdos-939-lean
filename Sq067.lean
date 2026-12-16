import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq067 : run [887410625, 115008417, 1419857, 11118009375] es = true := by decide +kernel
end SqLite
