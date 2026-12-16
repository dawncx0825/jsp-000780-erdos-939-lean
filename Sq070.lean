import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq070 : run [891474493, 232058125, 30074733, 371293] es = true := by decide +kernel
end SqLite
