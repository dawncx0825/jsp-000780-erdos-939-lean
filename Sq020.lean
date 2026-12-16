import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq020 : run [32019867, 14348907, 5250987, 1366875] es = true := by decide +kernel
end SqLite
