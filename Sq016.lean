import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq016 : run [7476917787, 6179939307, 5059495467, 4098790107] es = true := by decide +kernel
end SqLite
