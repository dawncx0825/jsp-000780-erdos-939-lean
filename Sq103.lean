import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq103 : run [7573350625, 7370050801, 7170871761, 6975757441] es = true := by decide +kernel
end SqLite
