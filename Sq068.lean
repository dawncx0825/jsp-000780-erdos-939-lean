import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq068 : run [4982259375, 1823259375, 474609375, 61509375] es = true := by decide +kernel
end SqLite
