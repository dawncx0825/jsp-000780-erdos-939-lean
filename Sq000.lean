import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq000 : run [3404825447, 1801088541, 893871739, 410338673] es = true := by decide +kernel
end SqLite
