import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq069 : run [759375, 10604499373, 5436100813, 2436053373] es = true := by decide +kernel
end SqLite
