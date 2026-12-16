import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq053 : run [11592740743, 10510100501, 8587340257, 7737809375] es = true := by decide +kernel
end SqLite
