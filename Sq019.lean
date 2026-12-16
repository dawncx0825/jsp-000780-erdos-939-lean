import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq019 : run [285012027, 182660427, 110716875, 62462907] es = true := by decide +kernel
end SqLite
