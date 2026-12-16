import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq106 : run [5393580481, 5236114321, 5082121521, 4931550625] es = true := by decide +kernel
end SqLite
