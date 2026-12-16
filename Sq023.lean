import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq023 : run [1291467969, 887503681, 594823321, 11990907009] es = true := by decide +kernel
end SqLite
