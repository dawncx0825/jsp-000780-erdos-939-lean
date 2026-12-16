import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq085 : run [8542188963, 7688671875, 6900772563, 6175038483] es = true := by decide +kernel
end SqLite
