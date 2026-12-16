import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq127 : run [112550881, 104060401, 96059601, 88529281] es = true := by decide +kernel
end SqLite
