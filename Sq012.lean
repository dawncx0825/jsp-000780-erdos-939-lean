import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq012 : run [34171875, 14076282141, 5415228513, 3105227259] es = true := by decide +kernel
end SqLite
