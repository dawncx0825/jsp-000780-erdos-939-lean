import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq046 : run [3557287449, 2989355625, 2492305929, 2059979769] es = true := by decide +kernel
end SqLite
