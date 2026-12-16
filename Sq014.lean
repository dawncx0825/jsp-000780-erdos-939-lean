import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq014 : run [16409334375, 4271484375, 553584375, 6834375] es = true := by decide +kernel
end SqLite
