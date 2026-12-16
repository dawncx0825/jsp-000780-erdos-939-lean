import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq058 : run [503284375, 418195493, 345025251, 229345007] es = true := by decide +kernel
end SqLite
