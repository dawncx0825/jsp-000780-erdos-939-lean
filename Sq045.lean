import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq045 : run [6670805625, 5752160649, 4931831529, 4202539929] es = true := by decide +kernel
end SqLite
