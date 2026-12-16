import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq050 : run [36905625, 20820969, 10673289, 4782969] es = true := by decide +kernel
end SqLite
