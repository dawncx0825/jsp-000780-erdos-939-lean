import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq042 : run [14946778125, 5469778125, 1423828125, 184528125] es = true := by decide +kernel
end SqLite
