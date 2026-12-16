import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq035 : run [307546875, 3796875, 14430015625, 11051265625] es = true := by decide +kernel
end SqLite
