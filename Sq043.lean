import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq043 : run [2278125, 16524331209, 14690167209, 13013105625] es = true := by decide +kernel
end SqLite
