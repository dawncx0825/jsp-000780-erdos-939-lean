import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq107 : run [4784350561, 4640470641, 4499860561, 4362470401] es = true := by decide +kernel
end SqLite
