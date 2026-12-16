import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq076 : run [110270727, 40353607, 10504375, 1361367] es = true := by decide +kernel
end SqLite
