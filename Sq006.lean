import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq006 : run [823543, 9191328125, 4613203125, 56953125] es = true := by decide +kernel
end SqLite
