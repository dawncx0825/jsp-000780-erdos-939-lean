import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq112 : run [2472973441, 2385443281, 2300257521, 2217373921] es = true := by decide +kernel
end SqLite
