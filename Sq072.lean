import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq072 : run [1056655611, 386683451, 100656875, 13045131] es = true := by decide +kernel
end SqLite
