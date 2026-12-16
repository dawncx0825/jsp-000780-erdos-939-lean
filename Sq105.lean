import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq105 : run [6059221281, 5887339441, 5719140625, 5554571841] es = true := by decide +kernel
end SqLite
