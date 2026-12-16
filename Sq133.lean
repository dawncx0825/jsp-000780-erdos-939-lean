import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq133 : run [9150625, 7890481, 6765201, 5764801] es = true := by decide +kernel
end SqLite
