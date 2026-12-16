import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq026 : run [1955143089, 24137569, 7119140625, 922640625] es = true := by decide +kernel
end SqLite
