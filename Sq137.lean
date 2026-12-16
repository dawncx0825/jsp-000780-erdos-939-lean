import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq137 : run [279841, 194481, 130321, 83521] es = true := by decide +kernel
end SqLite
