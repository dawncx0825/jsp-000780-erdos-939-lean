import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq066 : run [200564019, 2476099, 9315681777, 3409076657] es = true := by decide +kernel
end SqLite
