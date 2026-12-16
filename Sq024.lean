import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq024 : run [148035889, 6947055801, 85766121, 11432149083] es = true := by decide +kernel
end SqLite
