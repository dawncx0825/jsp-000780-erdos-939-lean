import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq009 : run [3955078125, 2231328125, 1143828125, 512578125] es = true := by decide +kernel
end SqLite
