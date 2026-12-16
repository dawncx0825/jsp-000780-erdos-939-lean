import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq130 : run [38950081, 35153041, 31640625, 28398241] es = true := by decide +kernel
end SqLite
