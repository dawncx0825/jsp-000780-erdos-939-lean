import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq013 : run [812017791, 352218537, 2977309629, 36756909] es = true := by decide +kernel
end SqLite
