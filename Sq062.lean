import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq062 : run [2318961231, 28629151, 12819468125, 1661403069] es = true := by decide +kernel
end SqLite
