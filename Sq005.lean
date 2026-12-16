import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq005 : run [5403265623, 1977326743, 514714375, 66706983] es = true := by decide +kernel
end SqLite
