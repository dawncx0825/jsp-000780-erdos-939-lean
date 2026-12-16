import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq100 : run [10355301121, 10098039121, 9845600625, 9597924961] es = true := by decide +kernel
end SqLite
