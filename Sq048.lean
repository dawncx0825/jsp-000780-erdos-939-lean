import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq048 : run [673246809, 515607849, 387420489, 284765625] es = true := by decide +kernel
end SqLite
