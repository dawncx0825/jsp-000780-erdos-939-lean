import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq061 : run [4254271875, 52521875, 3169966833, 39135393] es = true := by decide +kernel
end SqLite
